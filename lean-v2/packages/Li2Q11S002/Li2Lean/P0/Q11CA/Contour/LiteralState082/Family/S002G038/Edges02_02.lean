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
def q11EdgeS002G038082P02U : Rat := ((2376248972746115183309 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082P02LogArgument : Rat := ((5714621049944241896395518483460222672189481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082P02AtanArgument : Rat := ((2376248972746115183309 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082P02U_exact : q11EdgeS002G038082X - pinnedEdge 2 = q11EdgeS002G038082P02U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (16 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (2376248972746115183309 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 2) = N3.frac (2376248972746115183309) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P02U = N3.frac (2376248972746115183309) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2376248972746115183309 : Int) * 1260383001005667205000 = (2376248972746115183309 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 2) = q11EdgeS002G038082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P02LogArgument_exact : q11EdgeS002G038082P02U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P02LogArgument := by
  have hBridge1 : q11EdgeS002G038082P02U = N3.frac (2376248972746115183309) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376248972746115183309 : Int) * (2376248972746115183309 : Int) * (1588565309224051698690396527212512025000000 : Int) = (5646559180476967659219893483460222672189481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082P02U * q11EdgeS002G038082P02U) = N3.frac (5646559180476967659219893483460222672189481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02U ^ 2) = (q11EdgeS002G038082P02U * q11EdgeS002G038082P02U) := pow_two q11EdgeS002G038082P02U
  have hBridge8 : (q11EdgeS002G038082P02U ^ 2) = N3.frac (5646559180476967659219893483460222672189481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5646559180476967659219893483460222672189481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (5714621049944241896395518483460222672189481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P02U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (5714621049944241896395518483460222672189481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P02LogArgument = N3.frac (5714621049944241896395518483460222672189481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5714621049944241896395518483460222672189481 : Int) * 1588565309224051698690396527212512025000000 = (5714621049944241896395518483460222672189481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082P02U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P02AtanArgument_exact : q11EdgeS002G038082P02U / q11EdgeS002G038082Y = q11EdgeS002G038082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P02U = N3.frac (2376248972746115183309) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2376248972746115183309 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (2376248972746115183309 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P02U / q11EdgeS002G038082Y) = N3.frac (2376248972746115183309) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P02AtanArgument = N3.frac (2376248972746115183309) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2376248972746115183309 : Int) * 260886698525000000000 = (2376248972746115183309 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P02U / q11EdgeS002G038082Y) = q11EdgeS002G038082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P02LogK : Int := 2
def q11EdgeS002G038082P02LogDown : Rat := ((247207820803 : Rat) / 274877906944)
def q11EdgeS002G038082P02LogUp : Rat := ((988831283213 : Rat) / 1099511627776)
def q11EdgeS002G038082P02LogY : Rat := ((-27670086141 : Rat) / 522085727747)
theorem q11EdgeS002G038082P02LogK_exact : logRed q11EdgeS002G038082P02LogArgument = q11EdgeS002G038082P02LogK := by
  have hBridge1 : q11EdgeS002G038082P02LogArgument = N3.frac (5714621049944241896395518483460222672189481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-317075493696598427872739110395599878551079 : Int) * 5714621049944241896395518483460222672189481 + (1140630655962841452836780212052925660849393 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P02LogArgument.num = (5714621049944241896395518483460222672189481 : Int) ∧ q11EdgeS002G038082P02LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-317075493696598427872739110395599878551079) (1140630655962841452836780212052925660849393) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5714621049944241896395518483460222672189481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5714621049944241896395518483460222672189481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5714621049944241896395518483460222672189481 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5714621049944241896395518483460222672189481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (5714621049944241896395518483460222672189481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P02LogArgument / pow2z (2 : Int)) = N3.frac (5714621049944241896395518483460222672189481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6354261236896206794761586108850048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6354261236896206794761586108850048099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5714621049944241896395518483460222672189481 : Int) * 3 ≤ (4 : Int) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8273181797752101489859788985019524383431557 rfl
  have hBridge42 : (q11EdgeS002G038082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6354261236896206794761586108850048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6354261236896206794761586108850048099999999 rfl
  have hInt45 : (2 : Int) * 6354261236896206794761586108850048100000000 ≤ (5714621049944241896395518483460222672189481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4435340676040312099663383232680571816568443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5714621049944241896395518483460222672189481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G038082P02LogDown_exact : rdn (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK) = q11EdgeS002G038082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogArgument = N3.frac (5714621049944241896395518483460222672189481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5714621049944241896395518483460222672189481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (5714621049944241896395518483460222672189481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK) = N3.frac (5714621049944241896395518483460222672189481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6354261236896206794761586108850048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (988831283212 : Int) * 6354261236896206794761586108850048100000000 ≤ (5714621049944241896395518483460222672189481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2841116624720963242217390835554203014624256 rfl
  have hInt18 : (5714621049944241896395518483460222672189481 : Int) * 1099511627776 < ((988831283212 : Int)+1) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3513144612175243552544195273295845085375743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK)) = N3.frac (988831283212) 1099511627776 := root129_rdn_cert (988831283212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P02LogDown = N3.frac (247207820803) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988831283212 : Int) * 274877906944 = (247207820803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK)) = q11EdgeS002G038082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P02LogUp_exact : rup (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK) = q11EdgeS002G038082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogArgument = N3.frac (5714621049944241896395518483460222672189481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5714621049944241896395518483460222672189481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (5714621049944241896395518483460222672189481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK) = N3.frac (5714621049944241896395518483460222672189481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6354261236896206794761586108850048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((988831283213 : Int)-1) * 6354261236896206794761586108850048100000000 < (5714621049944241896395518483460222672189481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2841116624720963242217390835554203014624255 rfl
  have hInt18 : (5714621049944241896395518483460222672189481 : Int) * 1099511627776 ≤ (988831283213 : Int) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3513144612175243552544195273295845085375744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK)) = N3.frac (988831283213) 1099511627776 := root129_rup_cert (988831283213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P02LogUp = N3.frac (988831283213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988831283213 : Int) * 1099511627776 = (988831283213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P02LogArgument / pow2z q11EdgeS002G038082P02LogK)) = q11EdgeS002G038082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P02LogY_exact : logCoordinate q11EdgeS002G038082P02LogDown = q11EdgeS002G038082P02LogY := by
  have hBridge1 : q11EdgeS002G038082P02LogDown = N3.frac (247207820803) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((247207820803 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-27670086141 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P02LogDown - (1 : Rat)) = N3.frac (-27670086141) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((247207820803 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (522085727747 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P02LogDown + (1 : Rat)) = N3.frac (522085727747) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27670086141 : Int) * 274877906944 * (522085727747 : Int) = (-27670086141 : Int) * 274877906944 * (522085727747 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P02LogDown - (1 : Rat)) / (q11EdgeS002G038082P02LogDown + (1 : Rat))) = N3.frac (-27670086141) (522085727747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P02LogDown = ((q11EdgeS002G038082P02LogDown - (1 : Rat)) / (q11EdgeS002G038082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P02LogDown = N3.frac (-27670086141) (522085727747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt23 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27670086141 : Int) * 522085727747 = (-27670086141 : Int) * 522085727747 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P02LogDown = q11EdgeS002G038082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P02LogH0 : Rat := ((579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148 : Rat) / 579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865)
def q11EdgeS002G038082P02LogH1 : Rat := ((2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329 : Rat) / 6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955)
def q11EdgeS002G038082P02LogH2 : Rat := ((1562478445275255006748523235377305058635227069141629811388269687160493408 : Rat) / 7796714938007227121563410653431375205225263159917347573387092000209560665)
def q11EdgeS002G038082P02LogH3 : Rat := ((819049059294657367592306652162038737343145418855 : Rat) / 5720816392223526948560554727953240105463526662237)
def q11EdgeS002G038082P02LogH4 : Rat := ((3005199281291713905103028 : Rat) / 26984777204594345963904891)
def q11EdgeS002G038082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P02LogP1 : Rat := ((765633667050360271881 : Rat) / 272573507117114605696009)
def q11EdgeS002G038082P02LogP2 : Rat := ((586194912120981928265270192237928239278161 : Rat) / 74296316782123726604682528934457663707318528081)
def q11EdgeS002G038082P02LogP3 : Rat := ((448810560173451076528141318301046579892419041416602811145690841 : Rat) / 20251207631187602913151715982938636896688995220564539151654784416128729)
def q11EdgeS002G038082P02LogP4 : Rat := ((343624474996525725600737372957053837238071722950645895636505266799829834854331541921 : Rat) / 5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561)
def q11EdgeS002G038082P02LogP5 : Rat := ((263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401 : Rat) / 1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049)
def q11EdgeS002G038082P02LogP6 : Rat := ((201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281 : Rat) / 410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441)
theorem q11EdgeS002G038082P02LogH6_exact : hsum (q11EdgeS002G038082P02LogY ^ 2) 6 0 = q11EdgeS002G038082P02LogH6 := by
  have hBridge1 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt2 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge6 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge8 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P02LogH5_exact : hsum (q11EdgeS002G038082P02LogY ^ 2) 5 1 = q11EdgeS002G038082P02LogH5 := by
  have hBridge1 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt2 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge6 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge8 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765633667050360271881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 272573507117114605696009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH6)) = q11EdgeS002G038082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 5 0 q11EdgeS002G038082P02LogH6 q11EdgeS002G038082P02LogH5 q11EdgeS002G038082P02LogH6_exact hBridge32
theorem q11EdgeS002G038082P02LogH4_exact : hsum (q11EdgeS002G038082P02LogY ^ 2) 4 2 = q11EdgeS002G038082P02LogH4 := by
  have hBridge1 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt2 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge6 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge8 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogH4 = N3.frac (3005199281291713905103028) (26984777204594345963904891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2998308578288260662656099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765633667050360271881 : Int) * (1 : Int) * (2998308578288260662656099 : Int) = (765633667050360271881 : Int) * 272573507117114605696009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH5) = N3.frac (765633667050360271881) (2998308578288260662656099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2998308578288260662656099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26984777204594345963904891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2998308578288260662656099 + (765633667050360271881 : Int) * 9) * (26984777204594345963904891 : Int) = (3005199281291713905103028 : Int) * 9 * 2998308578288260662656099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH5)) = N3.frac (3005199281291713905103028) (26984777204594345963904891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26984777204594345963904891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26984777204594345963904891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3005199281291713905103028 : Int) * 26984777204594345963904891 = (3005199281291713905103028 : Int) * 26984777204594345963904891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH5)) = q11EdgeS002G038082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 4 1 q11EdgeS002G038082P02LogH5 q11EdgeS002G038082P02LogH4 q11EdgeS002G038082P02LogH5_exact hBridge32
theorem q11EdgeS002G038082P02LogH3_exact : hsum (q11EdgeS002G038082P02LogY ^ 2) 3 3 = q11EdgeS002G038082P02LogH3 := by
  have hBridge1 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt2 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge6 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge8 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogH3 = N3.frac (819049059294657367592306652162038737343145418855) (5720816392223526948560554727953240105463526662237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P02LogH4 = N3.frac (3005199281291713905103028) (26984777204594345963904891) := rfl
  have hInt19 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26984777204594345963904891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (817259484603360992651507818279034300780503808891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765633667050360271881 : Int) * (3005199281291713905103028 : Int) * (817259484603360992651507818279034300780503808891 : Int) = (255653527328053562971261983286348080377372852 : Int) * 272573507117114605696009 * 26984777204594345963904891 := rfl
  have hBridge23 : ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH4) = N3.frac (255653527328053562971261983286348080377372852) (817259484603360992651507818279034300780503808891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (817259484603360992651507818279034300780503808891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5720816392223526948560554727953240105463526662237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 817259484603360992651507818279034300780503808891 + (255653527328053562971261983286348080377372852 : Int) * 7) * (5720816392223526948560554727953240105463526662237 : Int) = (819049059294657367592306652162038737343145418855 : Int) * 7 * 817259484603360992651507818279034300780503808891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH4)) = N3.frac (819049059294657367592306652162038737343145418855) (5720816392223526948560554727953240105463526662237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5720816392223526948560554727953240105463526662237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5720816392223526948560554727953240105463526662237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (819049059294657367592306652162038737343145418855 : Int) * 5720816392223526948560554727953240105463526662237 = (819049059294657367592306652162038737343145418855 : Int) * 5720816392223526948560554727953240105463526662237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH4)) = q11EdgeS002G038082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 3 2 q11EdgeS002G038082P02LogH4 q11EdgeS002G038082P02LogH3 q11EdgeS002G038082P02LogH4_exact hBridge32
theorem q11EdgeS002G038082P02LogH2_exact : hsum (q11EdgeS002G038082P02LogY ^ 2) 2 4 = q11EdgeS002G038082P02LogH2 := by
  have hBridge1 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt2 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge6 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge8 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogH2 = N3.frac (1562478445275255006748523235377305058635227069141629811388269687160493408) (7796714938007227121563410653431375205225263159917347573387092000209560665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P02LogH3 = N3.frac (819049059294657367592306652162038737343145418855) (5720816392223526948560554727953240105463526662237) := rfl
  have hInt19 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5720816392223526948560554727953240105463526662237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1559342987601445424312682130686275041045052631983469514677418400041912133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765633667050360271881 : Int) * (819049059294657367592306652162038737343145418855 : Int) * (1559342987601445424312682130686275041045052631983469514677418400041912133 : Int) = (627091534761916487168220938206003518034887431632059342170257423716255 : Int) * 272573507117114605696009 * 5720816392223526948560554727953240105463526662237 := rfl
  have hBridge23 : ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH3) = N3.frac (627091534761916487168220938206003518034887431632059342170257423716255) (1559342987601445424312682130686275041045052631983469514677418400041912133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1559342987601445424312682130686275041045052631983469514677418400041912133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7796714938007227121563410653431375205225263159917347573387092000209560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1559342987601445424312682130686275041045052631983469514677418400041912133 + (627091534761916487168220938206003518034887431632059342170257423716255 : Int) * 5) * (7796714938007227121563410653431375205225263159917347573387092000209560665 : Int) = (1562478445275255006748523235377305058635227069141629811388269687160493408 : Int) * 5 * 1559342987601445424312682130686275041045052631983469514677418400041912133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH3)) = N3.frac (1562478445275255006748523235377305058635227069141629811388269687160493408) (7796714938007227121563410653431375205225263159917347573387092000209560665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7796714938007227121563410653431375205225263159917347573387092000209560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7796714938007227121563410653431375205225263159917347573387092000209560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1562478445275255006748523235377305058635227069141629811388269687160493408 : Int) * 7796714938007227121563410653431375205225263159917347573387092000209560665 = (1562478445275255006748523235377305058635227069141629811388269687160493408 : Int) * 7796714938007227121563410653431375205225263159917347573387092000209560665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH3)) = q11EdgeS002G038082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 2 3 q11EdgeS002G038082P02LogH3 q11EdgeS002G038082P02LogH2 q11EdgeS002G038082P02LogH3_exact hBridge32
theorem q11EdgeS002G038082P02LogH1_exact : hsum (q11EdgeS002G038082P02LogY ^ 2) 1 5 = q11EdgeS002G038082P02LogH1 := by
  have hBridge1 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt2 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge6 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge8 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogH1 = N3.frac (2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329) (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P02LogH2 = N3.frac (1562478445275255006748523235377305058635227069141629811388269687160493408) (7796714938007227121563410653431375205225263159917347573387092000209560665) := rfl
  have hInt19 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7796714938007227121563410653431375205225263159917347573387092000209560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2125177934645026683558953823461609486302729991747441914424461715404615644297081285478868433885985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765633667050360271881 : Int) * (1562478445275255006748523235377305058635227069141629811388269687160493408 : Int) * (2125177934645026683558953823461609486302729991747441914424461715404615644297081285478868433885985 : Int) = (1196286101743239154489245613558092320549385756694515256855862543962599396995920398908988260448 : Int) * 272573507117114605696009 * 7796714938007227121563410653431375205225263159917347573387092000209560665 := rfl
  have hBridge23 : ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH2) = N3.frac (1196286101743239154489245613558092320549385756694515256855862543962599396995920398908988260448) (2125177934645026683558953823461609486302729991747441914424461715404615644297081285478868433885985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2125177934645026683558953823461609486302729991747441914424461715404615644297081285478868433885985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2125177934645026683558953823461609486302729991747441914424461715404615644297081285478868433885985 + (1196286101743239154489245613558092320549385756694515256855862543962599396995920398908988260448 : Int) * 3) * (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 : Int) = (2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329 : Int) * 3 * 2125177934645026683558953823461609486302729991747441914424461715404615644297081285478868433885985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH2)) = N3.frac (2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329) (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329 : Int) * 6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 = (2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329 : Int) * 6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH2)) = q11EdgeS002G038082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 1 4 q11EdgeS002G038082P02LogH2 q11EdgeS002G038082P02LogH1 q11EdgeS002G038082P02LogH2_exact hBridge32
theorem q11EdgeS002G038082P02LogH0_exact : hsum (q11EdgeS002G038082P02LogY ^ 2) 0 6 = q11EdgeS002G038082P02LogH0 := by
  have hBridge1 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt2 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge6 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge8 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P02LogH0 = N3.frac (579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148) (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P02LogH1 = N3.frac (2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329) (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955) := rfl
  have hInt19 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765633667050360271881 : Int) * (2128766792950256401022421560302283763264378149017525460195029303036503442488069046675595398667329 : Int) * (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) = (543285175327179943789746171632749620765494993190055463007300311888517894838648053395573956259759159616627424504025283 : Int) * 272573507117114605696009 * 6375533803935080050676861470384828458908189975242325743273385146213846932891243856436605301657955 := rfl
  have hBridge23 : ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH1) = N3.frac (543285175327179943789746171632749620765494993190055463007300311888517894838648053395573956259759159616627424504025283) (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 + (543285175327179943789746171632749620765494993190055463007300311888517894838648053395573956259759159616627424504025283 : Int) * 1) * (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) = (579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148 : Int) * 1 * 579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH1)) = N3.frac (579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148) (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148 : Int) * 579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 = (579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148 : Int) * 579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P02LogY ^ 2) * q11EdgeS002G038082P02LogH1)) = q11EdgeS002G038082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 0 5 q11EdgeS002G038082P02LogH1 q11EdgeS002G038082P02LogH0 q11EdgeS002G038082P02LogH1_exact hBridge32
theorem q11EdgeS002G038082P02LogP0_exact : (q11EdgeS002G038082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P02LogP0 := by
  have hBridge1 : q11EdgeS002G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P02LogP1_exact : (q11EdgeS002G038082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P02LogP1 := by
  have hBridge1 : q11EdgeS002G038082P02LogP1 = N3.frac (765633667050360271881) (272573507117114605696009) := rfl
  have hBridge2 : q11EdgeS002G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt4 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge8 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge10 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (765633667050360271881 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 1 * 272573507117114605696009 := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogP0 * (q11EdgeS002G038082P02LogY ^ 2)) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765633667050360271881 : Int) * 272573507117114605696009 = (765633667050360271881 : Int) * 272573507117114605696009 := rfl
  have hBridge19 : (q11EdgeS002G038082P02LogP0 * (q11EdgeS002G038082P02LogY ^ 2)) = q11EdgeS002G038082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 0 q11EdgeS002G038082P02LogP0 q11EdgeS002G038082P02LogP1 q11EdgeS002G038082P02LogP0_exact hBridge19
theorem q11EdgeS002G038082P02LogP2_exact : (q11EdgeS002G038082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P02LogP2 := by
  have hBridge1 : q11EdgeS002G038082P02LogP2 = N3.frac (586194912120981928265270192237928239278161) (74296316782123726604682528934457663707318528081) := rfl
  have hBridge2 : q11EdgeS002G038082P02LogP1 = N3.frac (765633667050360271881) (272573507117114605696009) := rfl
  have hBridge3 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt4 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge8 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge10 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge9.trans hBridge8
  have hInt11 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74296316782123726604682528934457663707318528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (765633667050360271881 : Int) * (765633667050360271881 : Int) * (74296316782123726604682528934457663707318528081 : Int) = (586194912120981928265270192237928239278161 : Int) * 272573507117114605696009 * 272573507117114605696009 := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogP1 * (q11EdgeS002G038082P02LogY ^ 2)) = N3.frac (586194912120981928265270192237928239278161) (74296316782123726604682528934457663707318528081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74296316782123726604682528934457663707318528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74296316782123726604682528934457663707318528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (586194912120981928265270192237928239278161 : Int) * 74296316782123726604682528934457663707318528081 = (586194912120981928265270192237928239278161 : Int) * 74296316782123726604682528934457663707318528081 := rfl
  have hBridge19 : (q11EdgeS002G038082P02LogP1 * (q11EdgeS002G038082P02LogY ^ 2)) = q11EdgeS002G038082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 1 q11EdgeS002G038082P02LogP1 q11EdgeS002G038082P02LogP2 q11EdgeS002G038082P02LogP1_exact hBridge19
theorem q11EdgeS002G038082P02LogP3_exact : (q11EdgeS002G038082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P02LogP3 := by
  have hBridge1 : q11EdgeS002G038082P02LogP3 = N3.frac (448810560173451076528141318301046579892419041416602811145690841) (20251207631187602913151715982938636896688995220564539151654784416128729) := rfl
  have hBridge2 : q11EdgeS002G038082P02LogP2 = N3.frac (586194912120981928265270192237928239278161) (74296316782123726604682528934457663707318528081) := rfl
  have hBridge3 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt4 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge8 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge10 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge9.trans hBridge8
  have hInt11 : (74296316782123726604682528934457663707318528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20251207631187602913151715982938636896688995220564539151654784416128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (586194912120981928265270192237928239278161 : Int) * (765633667050360271881 : Int) * (20251207631187602913151715982938636896688995220564539151654784416128729 : Int) = (448810560173451076528141318301046579892419041416602811145690841 : Int) * 74296316782123726604682528934457663707318528081 * 272573507117114605696009 := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogP2 * (q11EdgeS002G038082P02LogY ^ 2)) = N3.frac (448810560173451076528141318301046579892419041416602811145690841) (20251207631187602913151715982938636896688995220564539151654784416128729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20251207631187602913151715982938636896688995220564539151654784416128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20251207631187602913151715982938636896688995220564539151654784416128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448810560173451076528141318301046579892419041416602811145690841 : Int) * 20251207631187602913151715982938636896688995220564539151654784416128729 = (448810560173451076528141318301046579892419041416602811145690841 : Int) * 20251207631187602913151715982938636896688995220564539151654784416128729 := rfl
  have hBridge19 : (q11EdgeS002G038082P02LogP2 * (q11EdgeS002G038082P02LogY ^ 2)) = q11EdgeS002G038082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 2 q11EdgeS002G038082P02LogP2 q11EdgeS002G038082P02LogP3 q11EdgeS002G038082P02LogP2_exact hBridge19
theorem q11EdgeS002G038082P02LogP4_exact : (q11EdgeS002G038082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P02LogP4 := by
  have hBridge1 : q11EdgeS002G038082P02LogP4 = N3.frac (343624474996525725600737372957053837238071722950645895636505266799829834854331541921) (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561) := rfl
  have hBridge2 : q11EdgeS002G038082P02LogP3 = N3.frac (448810560173451076528141318301046579892419041416602811145690841) (20251207631187602913151715982938636896688995220564539151654784416128729) := rfl
  have hBridge3 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt4 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge8 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge10 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge9.trans hBridge8
  have hInt11 : (20251207631187602913151715982938636896688995220564539151654784416128729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (448810560173451076528141318301046579892419041416602811145690841 : Int) * (765633667050360271881 : Int) * (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 : Int) = (343624474996525725600737372957053837238071722950645895636505266799829834854331541921 : Int) * 20251207631187602913151715982938636896688995220564539151654784416128729 * 272573507117114605696009 := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogP3 * (q11EdgeS002G038082P02LogY ^ 2)) = N3.frac (343624474996525725600737372957053837238071722950645895636505266799829834854331541921) (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (343624474996525725600737372957053837238071722950645895636505266799829834854331541921 : Int) * 5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 = (343624474996525725600737372957053837238071722950645895636505266799829834854331541921 : Int) * 5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 := rfl
  have hBridge19 : (q11EdgeS002G038082P02LogP3 * (q11EdgeS002G038082P02LogY ^ 2)) = q11EdgeS002G038082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 3 q11EdgeS002G038082P02LogP3 q11EdgeS002G038082P02LogP4 q11EdgeS002G038082P02LogP3_exact hBridge19
theorem q11EdgeS002G038082P02LogP5_exact : (q11EdgeS002G038082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P02LogP5 := by
  have hBridge1 : q11EdgeS002G038082P02LogP5 = N3.frac (263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401) (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049) := rfl
  have hBridge2 : q11EdgeS002G038082P02LogP4 = N3.frac (343624474996525725600737372957053837238071722950645895636505266799829834854331541921) (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561) := rfl
  have hBridge3 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt4 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge8 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge10 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge9.trans hBridge8
  have hInt11 : (5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (343624474996525725600737372957053837238071722950645895636505266799829834854331541921 : Int) * (765633667050360271881 : Int) * (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 : Int) = (263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401 : Int) * 5519942687389679697555724216783401263123974004538810167336264195856144530641769572672385542561 * 272573507117114605696009 := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogP4 * (q11EdgeS002G038082P02LogY ^ 2)) = N3.frac (263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401) (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401 : Int) * 1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 = (263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401 : Int) * 1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 := rfl
  have hBridge19 : (q11EdgeS002G038082P02LogP4 * (q11EdgeS002G038082P02LogY ^ 2)) = q11EdgeS002G038082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 4 q11EdgeS002G038082P02LogP4 q11EdgeS002G038082P02LogP5 q11EdgeS002G038082P02LogP4_exact hBridge19
theorem q11EdgeS002G038082P02LogP6_exact : (q11EdgeS002G038082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P02LogP6 := by
  have hBridge1 : q11EdgeS002G038082P02LogP6 = N3.frac (201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281) (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441) := rfl
  have hBridge2 : q11EdgeS002G038082P02LogP5 = N3.frac (263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401) (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049) := rfl
  have hBridge3 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hInt4 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge8 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge10 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge9.trans hBridge8
  have hInt11 : (1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263090466879844825537319254832719699077200933431774691186649461333578228220254142562538920788655509023401 : Int) * (765633667050360271881 : Int) * (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 : Int) = (201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281 : Int) * 1504590137387275582067673686456641625431515836080441016235587362985667391446777003331864028023942157157876592497339049 * 272573507117114605696009 := rfl
  have hBridge15 : (q11EdgeS002G038082P02LogP5 * (q11EdgeS002G038082P02LogY ^ 2)) = N3.frac (201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281) (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281 : Int) * 410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 = (201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281 : Int) * 410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 := rfl
  have hBridge19 : (q11EdgeS002G038082P02LogP5 * (q11EdgeS002G038082P02LogY ^ 2)) = q11EdgeS002G038082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02LogY ^ 2) 5 q11EdgeS002G038082P02LogP5 q11EdgeS002G038082P02LogP6 q11EdgeS002G038082P02LogP5_exact hBridge19
def q11EdgeS002G038082P02LogPositive : QI := ⟨((1407591156857 : Rat) / 1099511627776), ((1407591156859 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P02LogPositive_exact : logPos q11EdgeS002G038082P02LogArgument q11EdgeS002G038082P02LogK = q11EdgeS002G038082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P02LogArgument q11EdgeS002G038082P02LogK q11EdgeS002G038082P02LogDown q11EdgeS002G038082P02LogUp q11EdgeS002G038082P02LogY q11EdgeS002G038082P02LogH0 q11EdgeS002G038082P02LogP6 q11EdgeS002G038082P02LogPositive
    q11EdgeS002G038082P02LogDown_exact q11EdgeS002G038082P02LogUp_exact q11EdgeS002G038082P02LogY_exact q11EdgeS002G038082P02LogH0_exact q11EdgeS002G038082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P02LogDown = N3.frac (247207820803) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G038082P02LogUp = N3.frac (988831283213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P02LogY = N3.frac (-27670086141) (522085727747) := rfl
  have hBridge7 : q11EdgeS002G038082P02LogH0 = N3.frac (579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148) (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865) := rfl
  have hBridge8 : q11EdgeS002G038082P02LogP6 = N3.frac (201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281) (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (247207820803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247207820802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (522085727747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522085727746 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27670086141 : Int) * 1 < (0 : Int) * 522085727747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27670086140 rfl
  have hBridge16 : q11EdgeS002G038082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082P02LogY) = N3.frac (27670086141) (522085727747) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27670086141) (522085727747))
  have hInt18 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27670086141 : Int) * (579810488069428279039844115457439775411899091884159846713708435061370463601847794336163224745477489665399115535979559148 : Int) * (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 : Int) = (-16043406150336333269653871445919308204966941628834376951981668163706425349376233596052488340143704939218030794025765786440364567868 : Int) * 522085727747 * 579267202894101099096054369285807025791133596890969791250701134749481945707009146282767650789217730505782488111475533865 := rfl
  have hBridge22 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0) = N3.frac (-16043406150336333269653871445919308204966941628834376951981668163706425349376233596052488340143704939218030794025765786440364567868) (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16043406150336333269653871445919308204966941628834376951981668163706425349376233596052488340143704939218030794025765786440364567868 : Int) * (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 : Int) = (-32086812300672666539307742891838616409933883257668753903963336327412850698752467192104976680287409878436061588051531572880729135736 : Int) * 1 * 302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) = N3.frac (-32086812300672666539307742891838616409933883257668753903963336327412850698752467192104976680287409878436061588051531572880729135736) (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214113314219450861502753314250399852776914684597069466383774253835236068841904737020644058461165487058087322867151531915438588698509549486514251559721427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27670086141 : Int) * (201430918923206949608481197600433064372885953979384894947118164336896690493837259249851716124006843469899110816333923151287281 : Int) * (214113314219450861502753314250399852776914684597069466383774253835236068841904737020644058461165487058087322867151531915438588698509549486514251559721427 : Int) = (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621 : Int) * 522085727747 * 410111410521471003253866916801886188943651588192453554670747489130626423850362793780077905687406948609407842049518189384343198542191099155441 := rfl
  have hBridge32 : ((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) = N3.frac (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621) (214113314219450861502753314250399852776914684597069466383774253835236068841904737020644058461165487058087322867151531915438588698509549486514251559721427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (522085727747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27670086141 : Int) * (-27670086141 : Int) * (272573507117114605696009 : Int) = (765633667050360271881 : Int) * 522085727747 * 522085727747 := rfl
  have hBridge37 : (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) = N3.frac (765633667050360271881) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082P02LogY ^ 2) = (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogY) := pow_two q11EdgeS002G038082P02LogY
  have hBridge39 : (q11EdgeS002G038082P02LogY ^ 2) = N3.frac (765633667050360271881) (272573507117114605696009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 272573507117114605696009 - (765633667050360271881 : Int) * 1) * (272573507117114605696009 : Int) = (271807873450064245424128 : Int) * 1 * 272573507117114605696009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2)) = N3.frac (271807873450064245424128) (272573507117114605696009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (214113314219450861502753314250399852776914684597069466383774253835236068841904737020644058461165487058087322867151531915438588698509549486514251559721427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (272573507117114605696009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (213511889804936105938580868799279297901134174081180680189105623293106077081148055544029181018631863557469648230021708929901225740543822399430063432925184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (271807873450064245424128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621 : Int) * 272573507117114605696009 * (213511889804936105938580868799279297901134174081180680189105623293106077081148055544029181018631863557469648230021708929901225740543822399430063432925184 : Int) = (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621 : Int) * 214113314219450861502753314250399852776914684597069466383774253835236068841904737020644058461165487058087322867151531915438588698509549486514251559721427 * (271807873450064245424128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))) = N3.frac (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621) (213511889804936105938580868799279297901134174081180680189105623293106077081148055544029181018631863557469648230021708929901225740543822399430063432925184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (213511889804936105938580868799279297901134174081180680189105623293106077081148055544029181018631863557469648230021708929901225740543822399430063432925184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621 : Int) * (106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 : Int) = (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621 : Int) * 1 * 213511889804936105938580868799279297901134174081180680189105623293106077081148055544029181018631863557469648230021708929901225740543822399430063432925184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2)))) = N3.frac (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621) (106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G038082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G038082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G038082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((988831283213 : Int) * 274877906944 - (247207820803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G038082P02LogUp - q11EdgeS002G038082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (988831283212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (247207820803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (988831283212 : Int) = (1 : Int) * 1099511627776 * (247207820803 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082P02LogUp - q11EdgeS002G038082P02LogDown) / q11EdgeS002G038082P02LogDown) = N3.frac (1) (988831283212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32086812300672666539307742891838616409933883257668753903963336327412850698752467192104976680287409878436061588051531572880729135736 : Int) * 106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 - (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621 : Int) * 302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155) * (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) = (-4360724108618602609567878392116216073510571692642018842500702651400742466159555671420867291205727636990297014833026514729668182263265248386039141554678189 : Int) * 302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 * 106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) = N3.frac (-4360724108618602609567878392116216073510571692642018842500702651400742466159555671420867291205727636990297014833026514729668182263265248386039141554678189) (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4360724108618602609567878392116216073510571692642018842500702651400742466159555671420867291205727636990297014833026514729668182263265248386039141554678189 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920) * (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 : Int) = (5017987651690818475605084204394483182843389991403696240186791792152150254105622924731932110994360901205369664194263777087785820836049165846442371540027741478271914616803 : Int) * 41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) + ((q11EdgeS002G038082P02LogK : Rat) * L2.lo)) = N3.frac (5017987651690818475605084204394483182843389991403696240186791792152150254105622924731932110994360901205369664194263777087785820836049165846442371540027741478271914616803) (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32086812300672666539307742891838616409933883257668753903963336327412850698752467192104976680287409878436061588051531572880729135736 : Int) * 106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 + (5573610878065923259636520961782825390102352491378541781380995246907725570582292793078746026627947996885611736867264483416593240307672621 : Int) * 302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155) * (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) = (-4360724108618598317887502281355306153389431119866468463689284289923570802793215552472177942840276966355856511313068912808630794469613017609244104646760019 : Int) * 302427139182935876894956109244859645698369582352923700077714975259681992155681412575823928807598297731947172697368079759893868652155 * 106755944902468052969290434399639648950567087040590340094552811646553038540574027772014590509315931778734824115010854464950612870271911199715031716462592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) = N3.frac (-4360724108618598317887502281355306153389431119866468463689284289923570802793215552472177942840276966355856511313068912808630794469613017609244104646760019) (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (988831283212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4360724108618598317887502281355306153389431119866468463689284289923570802793215552472177942840276966355856511313068912808630794469613017609244104646760019 : Int) * 988831283212 + (1 : Int) * 41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920) * (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) = (-4360724108577033048376668689274380760859444705966159841714020737225423651524422488034776976196813065732404768431021422212315274218634979263902494249227859 : Int) * 41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 * 988831283212 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) + ((q11EdgeS002G038082P02LogUp - q11EdgeS002G038082P02LogDown) / q11EdgeS002G038082P02LogDown)) = N3.frac (-4360724108577033048376668689274380760859444705966159841714020737225423651524422488034776976196813065732404768431021422212315274218634979263902494249227859) (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4360724108577033048376668689274380760859444705966159841714020737225423651524422488034776976196813065732404768431021422212315274218634979263902494249227859 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920) * (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 : Int) = (5017987651694782857898157074688742799069346013777237264440505263678923075198985623129943905531443246466213273154813928911495186929988816101659792043220614634226330359837 : Int) * 41101038787450200393176817243861264845968328510627280936402832483922919838121000692225617346086633734812907284279178969005985955054685811890287210838097920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) + ((q11EdgeS002G038082P02LogUp - q11EdgeS002G038082P02LogDown) / q11EdgeS002G038082P02LogDown)) + ((q11EdgeS002G038082P02LogK : Rat) * L2.hi)) = N3.frac (5017987651694782857898157074688742799069346013777237264440505263678923075198985623129943905531443246466213273154813928911495186929988816101659792043220614634226330359837) (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1407591156857 : Int) * 3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 ≤ (5017987651690818475605084204394483182843389991403696240186791792152150254105622924731932110994360901205369664194263777087785820836049165846442371540027741478271914616803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774003456775881289493249429591819642463511529674311162159522200382630814372415619328523519230079836404522225444017865086872816017755527432061634027665375865153811120128 rfl
  have hInt115 : (5017987651690818475605084204394483182843389991403696240186791792152150254105622924731932110994360901205369664194263777087785820836049165846442371540027741478271914616803 : Int) * 1099511627776 < ((1407591156857 : Int)+1) * 3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3145697050144952335649498186590628253155721459696729271381092164615511412621240605134521347912276438659269744263392848967805715157351075416972409364334624134846188879871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) + ((q11EdgeS002G038082P02LogK : Rat) * L2.lo))) = N3.frac (1407591156857) 1099511627776 := root129_rdn_cert (1407591156857 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1407591156859 : Int)-1) * 3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 < (5017987651694782857898157074688742799069346013777237264440505263678923075198985623129943905531443246466213273154813928911495186929988816101659792043220614634226330359837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1213187378037950770576408558751339728566645230618065419720720319903337172536455128379752483589519364521647055907227255316882065664888778840500559621399336343507684032511 rfl
  have hInt119 : (5017987651694782857898157074688742799069346013777237264440505263678923075198985623129943905531443246466213273154813928911495186929988816101659792043220614634226330359837 : Int) * 1099511627776 ≤ (1407591156859 : Int) * 3919700506920833625142747616182447895619232989371040433540614364998142226993656224463044867142356275063791969707410714054678531175106602849034043392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2706513128882882854566339057431108167052587758752975013819894045094805054457201096083292383552836910542144913800183458737796465510217824008533483770600663656492315967488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) + ((q11EdgeS002G038082P02LogUp - q11EdgeS002G038082P02LogDown) / q11EdgeS002G038082P02LogDown)) + ((q11EdgeS002G038082P02LogK : Rat) * L2.hi))) = N3.frac (1407591156859) 1099511627776 := root129_rup_cert (1407591156859 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082P02LogPositive.lo = N3.frac (1407591156857) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G038082P02LogPositive.hi = N3.frac (1407591156859) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1407591156857 : Int) * 1099511627776 = (1407591156857 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) + ((q11EdgeS002G038082P02LogK : Rat) * L2.lo))) = q11EdgeS002G038082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1407591156859 : Int) * 1099511627776 = (1407591156859 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082P02LogY * q11EdgeS002G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P02LogY) * q11EdgeS002G038082P02LogP6) / ((1 : Rat) - (q11EdgeS002G038082P02LogY ^ 2))))) + ((q11EdgeS002G038082P02LogUp - q11EdgeS002G038082P02LogDown) / q11EdgeS002G038082P02LogDown)) + ((q11EdgeS002G038082P02LogK : Rat) * L2.hi))) = q11EdgeS002G038082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082P02LogValue : QI := ⟨((1407591156857 : Rat) / 1099511627776), ((1407591156859 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P02LogValue_exact : logI q11EdgeS002G038082P02LogArgument = q11EdgeS002G038082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P02LogArgument q11EdgeS002G038082P02LogK q11EdgeS002G038082P02LogPositive q11EdgeS002G038082P02LogValue q11EdgeS002G038082P02LogK_exact q11EdgeS002G038082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P02LogArgument = N3.frac (5714621049944241896395518483460222672189481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (5714621049944241896395518483460222672189481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5714621049944241896395518483460222672189480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P02LogPositive.lo = N3.frac (1407591156857) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082P02LogPositive.hi = N3.frac (1407591156859) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082P02LogValue.lo = N3.frac (1407591156857) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082P02LogValue.hi = N3.frac (1407591156859) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1407591156857 : Int) * 1099511627776 = (1407591156857 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082P02LogPositive.lo = q11EdgeS002G038082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1407591156859 : Int) * 1099511627776 = (1407591156859 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082P02LogPositive.hi = q11EdgeS002G038082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P02AtanMagnitude : Rat := ((2376248972746115183309 : Rat) / 260886698525000000000)
def q11EdgeS002G038082P02AtanReduced : Rat := ((260886698525000000000 : Rat) / 2376248972746115183309)
def q11EdgeS002G038082P02AtanRatio : Rat := ((260886698525000000000 : Rat) / 2376248972746115183309)
def q11EdgeS002G038082P02AtanDown : Rat := ((15089325753 : Rat) / 137438953472)
def q11EdgeS002G038082P02AtanUp : Rat := ((120714606025 : Rat) / 1099511627776)
def q11EdgeS002G038082P02AtanIndex : Nat := 0
theorem q11EdgeS002G038082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P02AtanArgument = q11EdgeS002G038082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P02AtanArgument = N3.frac (2376248972746115183309) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (2376248972746115183309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376248972746115183309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P02AtanMagnitude = N3.frac (2376248972746115183309) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2376248972746115183309 : Int) * 260886698525000000000 = (2376248972746115183309 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082P02AtanArgument = q11EdgeS002G038082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P02AtanMagnitude = q11EdgeS002G038082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P02AtanMagnitude = N3.frac (2376248972746115183309) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (2376248972746115183309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115362274221115183308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (2376248972746115183309 : Int) = (260886698525000000000 : Int) * 1 * (2376248972746115183309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P02AtanMagnitude) = N3.frac (260886698525000000000) (2376248972746115183309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P02AtanReduced = N3.frac (260886698525000000000) (2376248972746115183309) := rfl
  have hInt14 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 2376248972746115183309 = (260886698525000000000 : Int) * 2376248972746115183309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P02AtanMagnitude) = q11EdgeS002G038082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P02AtanIndex_exact : atIdx q11EdgeS002G038082P02AtanReduced = q11EdgeS002G038082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P02AtanReduced = N3.frac (260886698525000000000) (2376248972746115183309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2376248972746115183309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376248972746115183308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 2376248972746115183309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289155384546115183308 rfl
  have hBridge13 : q11EdgeS002G038082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082P02AtanIndex]
theorem q11EdgeS002G038082P02AtanRatio_exact : (q11EdgeS002G038082P02AtanReduced - (q11EdgeS002G038082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P02AtanReduced * ((q11EdgeS002G038082P02AtanIndex : Rat) / 4)) = q11EdgeS002G038082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P02AtanReduced = N3.frac (260886698525000000000) (2376248972746115183309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 2376248972746115183309) * (2376248972746115183309 : Int) = (260886698525000000000 : Int) * 2376248972746115183309 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082P02AtanReduced - ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (2376248972746115183309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2376248972746115183309 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082P02AtanReduced * ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P02AtanReduced * ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (2376248972746115183309 : Int) = (260886698525000000000 : Int) * 2376248972746115183309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P02AtanReduced - ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P02AtanReduced * ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (2376248972746115183309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P02AtanRatio = N3.frac (260886698525000000000) (2376248972746115183309) := rfl
  have hInt35 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2376248972746115183309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 2376248972746115183309 = (260886698525000000000 : Int) * 2376248972746115183309 := rfl
  have hBridge38 : ((q11EdgeS002G038082P02AtanReduced - ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P02AtanReduced * ((q11EdgeS002G038082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P02AtanDown_exact : rdn q11EdgeS002G038082P02AtanRatio = q11EdgeS002G038082P02AtanDown := by
  have hBridge1 : q11EdgeS002G038082P02AtanRatio = N3.frac (260886698525000000000) (2376248972746115183309) := rfl
  have hInt2 : 0 < (2376248972746115183309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120714606024 : Int) * 2376248972746115183309 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347320500729524346584 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((120714606024 : Int)+1) * 2376248972746115183309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028928472016590836724 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P02AtanRatio) = N3.frac (120714606024) 1099511627776 := root129_rdn_cert (120714606024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120714606024 : Int) * 137438953472 = (15089325753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P02AtanRatio) = q11EdgeS002G038082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P02AtanUp_exact : rup q11EdgeS002G038082P02AtanRatio = q11EdgeS002G038082P02AtanUp := by
  have hBridge1 : q11EdgeS002G038082P02AtanRatio = N3.frac (260886698525000000000) (2376248972746115183309) := rfl
  have hInt2 : 0 < (2376248972746115183309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120714606025 : Int)-1) * 2376248972746115183309 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347320500729524346583 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (120714606025 : Int) * 2376248972746115183309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2028928472016590836725 rfl
  have hBridge5 : (rup q11EdgeS002G038082P02AtanRatio) = N3.frac (120714606025) 1099511627776 := root129_rup_cert (120714606025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P02AtanUp = N3.frac (120714606025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120714606025 : Int) * 1099511627776 = (120714606025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P02AtanRatio) = q11EdgeS002G038082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P02AtanH0 : Rat := ((922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G038082P02AtanH1 : Rat := ((48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G038082P02AtanH2 : Rat := ((514552157124752568208152921553876042895118318107694976408943438818733 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G038082P02AtanH3 : Rat := ((3888497457795574801368072316853552213154293415 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G038082P02AtanH4 : Rat := ((205734935481143048249543 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G038082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P02AtanP1 : Rat := ((227687751680149017009 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G038082P02AtanP2 : Rat := ((51841712265161201517882598856308971306081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G038082P02AtanP3 : Rat := ((11803722908903759263277285184941370184989929985649979014131729 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G038082P02AtanP4 : Rat := ((2687563130583765355638527869847743194614842816698587361228417296154653398987578561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G038082P02AtanP5 : Rat := ((611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G038082P02AtanP6 : Rat := ((139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G038082P02AtanH6_exact : hsum (-q11EdgeS002G038082P02AtanDown ^ 2) 6 0 = q11EdgeS002G038082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge8 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (-227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P02AtanH5_exact : hsum (-q11EdgeS002G038082P02AtanDown ^ 2) 5 1 = q11EdgeS002G038082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge8 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (-227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-227687751680149017009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH6)) = q11EdgeS002G038082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P02AtanDown ^ 2) 5 0 q11EdgeS002G038082P02AtanH6 q11EdgeS002G038082P02AtanH5 q11EdgeS002G038082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff61a46c38df158b : q11EdgeS002G038082P02AtanH4 = N3.frac (205734935481143048249543) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanH4_exact : hsum (-q11EdgeS002G038082P02AtanDown ^ 2) 4 2 = q11EdgeS002G038082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge8 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (-227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P02AtanH4 = N3.frac (205734935481143048249543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ff61a46c38df158b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-227687751680149017009 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-227687751680149017009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH5) = N3.frac (-227687751680149017009) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-227687751680149017009 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205734935481143048249543 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH5)) = N3.frac (205734935481143048249543) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205734935481143048249543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205734935481143048249543 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH5)) = q11EdgeS002G038082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P02AtanDown ^ 2) 4 1 q11EdgeS002G038082P02AtanH5 q11EdgeS002G038082P02AtanH4 q11EdgeS002G038082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3babd0fed5de72a0 : q11EdgeS002G038082P02AtanH3 = N3.frac (3888497457795574801368072316853552213154293415) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanH3_exact : hsum (-q11EdgeS002G038082P02AtanDown ^ 2) 3 3 = q11EdgeS002G038082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge8 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (-227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P02AtanH3 = N3.frac (3888497457795574801368072316853552213154293415) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3babd0fed5de72a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P02AtanH4 = N3.frac (205734935481143048249543) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ff61a46c38df158b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-227687751680149017009 : Int) * (205734935481143048249543 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-5204813877973553077459157018937058842608543 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH4) = N3.frac (-5204813877973553077459157018937058842608543) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-5204813877973553077459157018937058842608543 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3888497457795574801368072316853552213154293415 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH4)) = N3.frac (3888497457795574801368072316853552213154293415) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3888497457795574801368072316853552213154293415 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3888497457795574801368072316853552213154293415 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH4)) = q11EdgeS002G038082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P02AtanDown ^ 2) 3 2 q11EdgeS002G038082P02AtanH4 q11EdgeS002G038082P02AtanH3 q11EdgeS002G038082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9687ab1c1afa7ab1 : q11EdgeS002G038082P02AtanH2 = N3.frac (514552157124752568208152921553876042895118318107694976408943438818733) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanH2_exact : hsum (-q11EdgeS002G038082P02AtanDown ^ 2) 2 4 = q11EdgeS002G038082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge8 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (-227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P02AtanH2 = N3.frac (514552157124752568208152921553876042895118318107694976408943438818733) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9687ab1c1afa7ab1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P02AtanH3 = N3.frac (3888497457795574801368072316853552213154293415) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3babd0fed5de72a0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-227687751680149017009 : Int) * (3888497457795574801368072316853552213154293415 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-885363243579449567837423774250369514479342405242208770460211695735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH3) = N3.frac (-885363243579449567837423774250369514479342405242208770460211695735) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-885363243579449567837423774250369514479342405242208770460211695735 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (514552157124752568208152921553876042895118318107694976408943438818733 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH3)) = N3.frac (514552157124752568208152921553876042895118318107694976408943438818733) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (514552157124752568208152921553876042895118318107694976408943438818733 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (514552157124752568208152921553876042895118318107694976408943438818733 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH3)) = q11EdgeS002G038082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P02AtanDown ^ 2) 2 3 q11EdgeS002G038082P02AtanH3 q11EdgeS002G038082P02AtanH2 q11EdgeS002G038082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3287eb3e4ede0b69 : q11EdgeS002G038082P02AtanH1 = N3.frac (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanH1_exact : hsum (-q11EdgeS002G038082P02AtanDown ^ 2) 1 5 = q11EdgeS002G038082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge8 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (-227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P02AtanH1 = N3.frac (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3287eb3e4ede0b69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P02AtanH2 = N3.frac (514552157124752568208152921553876042895118318107694976408943438818733) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9687ab1c1afa7ab1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-227687751680149017009 : Int) * (514552157124752568208152921553876042895118318107694976408943438818733 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-117157223777905682555049413621804895633989298137793087518248491074193738148324382084829597 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH2) = N3.frac (-117157223777905682555049413621804895633989298137793087518248491074193738148324382084829597) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-117157223777905682555049413621804895633989298137793087518248491074193738148324382084829597 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH2)) = N3.frac (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH2)) = q11EdgeS002G038082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P02AtanDown ^ 2) 1 4 q11EdgeS002G038082P02AtanH2 q11EdgeS002G038082P02AtanH1 q11EdgeS002G038082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ea670d66351b384 : q11EdgeS002G038082P02AtanH0 = N3.frac (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanH0_exact : hsum (-q11EdgeS002G038082P02AtanDown ^ 2) 0 6 = q11EdgeS002G038082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge8 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (-227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P02AtanH0 = N3.frac (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2ea670d66351b384
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P02AtanH1 = N3.frac (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3287eb3e4ede0b69
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-227687751680149017009 : Int) * (48664706509214854403169326136485247313398990328173211768377384089367218811110316346283510569 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3693452537085814423374679387632839183792660334643697317436229268506491147852184074996241680208031494310337422707 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH1) = N3.frac (-3693452537085814423374679387632839183792660334643697317436229268506491147852184074996241680208031494310337422707) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3693452537085814423374679387632839183792660334643697317436229268506491147852184074996241680208031494310337422707 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH1)) = N3.frac (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P02AtanDown ^ 2)) * q11EdgeS002G038082P02AtanH1)) = q11EdgeS002G038082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P02AtanDown ^ 2) 0 5 q11EdgeS002G038082P02AtanH1 q11EdgeS002G038082P02AtanH0 q11EdgeS002G038082P02AtanH1_exact hBridge33
theorem q11EdgeS002G038082P02AtanP0_exact : (q11EdgeS002G038082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_509c00b7b941141c : q11EdgeS002G038082P02AtanP1 = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanP1_exact : (q11EdgeS002G038082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P02AtanP1 = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_509c00b7b941141c
  have hBridge2 : q11EdgeS002G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge10 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (227687751680149017009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02AtanP0 * (q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227687751680149017009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (227687751680149017009 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P02AtanP0 * (q11EdgeS002G038082P02AtanDown ^ 2)) = q11EdgeS002G038082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02AtanDown ^ 2) 0 q11EdgeS002G038082P02AtanP0 q11EdgeS002G038082P02AtanP1 q11EdgeS002G038082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fb09f91cf71398f : q11EdgeS002G038082P02AtanP2 = N3.frac (51841712265161201517882598856308971306081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanP2_exact : (q11EdgeS002G038082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P02AtanP2 = N3.frac (51841712265161201517882598856308971306081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3fb09f91cf71398f
  have hBridge2 : q11EdgeS002G038082P02AtanP1 = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_509c00b7b941141c
  have hBridge3 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge10 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227687751680149017009 : Int) * (227687751680149017009 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (51841712265161201517882598856308971306081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02AtanP1 * (q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (51841712265161201517882598856308971306081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51841712265161201517882598856308971306081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (51841712265161201517882598856308971306081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P02AtanP1 * (q11EdgeS002G038082P02AtanDown ^ 2)) = q11EdgeS002G038082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02AtanDown ^ 2) 1 q11EdgeS002G038082P02AtanP1 q11EdgeS002G038082P02AtanP2 q11EdgeS002G038082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_77b2eb05fbacb729 : q11EdgeS002G038082P02AtanP3 = N3.frac (11803722908903759263277285184941370184989929985649979014131729) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanP3_exact : (q11EdgeS002G038082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P02AtanP3 = N3.frac (11803722908903759263277285184941370184989929985649979014131729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_77b2eb05fbacb729
  have hBridge2 : q11EdgeS002G038082P02AtanP2 = N3.frac (51841712265161201517882598856308971306081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3fb09f91cf71398f
  have hBridge3 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge10 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51841712265161201517882598856308971306081 : Int) * (227687751680149017009 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11803722908903759263277285184941370184989929985649979014131729 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02AtanP2 * (q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (11803722908903759263277285184941370184989929985649979014131729) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11803722908903759263277285184941370184989929985649979014131729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11803722908903759263277285184941370184989929985649979014131729 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P02AtanP2 * (q11EdgeS002G038082P02AtanDown ^ 2)) = q11EdgeS002G038082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02AtanDown ^ 2) 2 q11EdgeS002G038082P02AtanP2 q11EdgeS002G038082P02AtanP3 q11EdgeS002G038082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92bf125405786e7e : q11EdgeS002G038082P02AtanP4 = N3.frac (2687563130583765355638527869847743194614842816698587361228417296154653398987578561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanP4_exact : (q11EdgeS002G038082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P02AtanP4 = N3.frac (2687563130583765355638527869847743194614842816698587361228417296154653398987578561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_92bf125405786e7e
  have hBridge2 : q11EdgeS002G038082P02AtanP3 = N3.frac (11803722908903759263277285184941370184989929985649979014131729) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_77b2eb05fbacb729
  have hBridge3 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge10 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11803722908903759263277285184941370184989929985649979014131729 : Int) * (227687751680149017009 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2687563130583765355638527869847743194614842816698587361228417296154653398987578561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02AtanP3 * (q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (2687563130583765355638527869847743194614842816698587361228417296154653398987578561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2687563130583765355638527869847743194614842816698587361228417296154653398987578561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2687563130583765355638527869847743194614842816698587361228417296154653398987578561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P02AtanP3 * (q11EdgeS002G038082P02AtanDown ^ 2)) = q11EdgeS002G038082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02AtanDown ^ 2) 3 q11EdgeS002G038082P02AtanP3 q11EdgeS002G038082P02AtanP4 q11EdgeS002G038082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b9c9e5376366a8f2 : q11EdgeS002G038082P02AtanP5 = N3.frac (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanP5_exact : (q11EdgeS002G038082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P02AtanP5 = N3.frac (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b9c9e5376366a8f2
  have hBridge2 : q11EdgeS002G038082P02AtanP4 = N3.frac (2687563130583765355638527869847743194614842816698587361228417296154653398987578561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_92bf125405786e7e
  have hBridge3 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge10 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2687563130583765355638527869847743194614842816698587361228417296154653398987578561 : Int) * (227687751680149017009 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02AtanP4 * (q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P02AtanP4 * (q11EdgeS002G038082P02AtanDown ^ 2)) = q11EdgeS002G038082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02AtanDown ^ 2) 4 q11EdgeS002G038082P02AtanP4 q11EdgeS002G038082P02AtanP5 q11EdgeS002G038082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f1f29749227bba26 : q11EdgeS002G038082P02AtanP6 = N3.frac (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanP6_exact : (q11EdgeS002G038082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P02AtanP6 = N3.frac (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f1f29749227bba26
  have hBridge2 : q11EdgeS002G038082P02AtanP5 = N3.frac (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b9c9e5376366a8f2
  have hBridge3 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15089325753 : Int) * (15089325753 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227687751680149017009 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P02AtanDown ^ 2) = (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanDown) := pow_two q11EdgeS002G038082P02AtanDown
  have hBridge10 : (q11EdgeS002G038082P02AtanDown ^ 2) = N3.frac (227687751680149017009) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (611925206701080272353230290607907386612202096466961325293711895829373203296428584452408545065312744049 : Int) * (227687751680149017009 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P02AtanP5 * (q11EdgeS002G038082P02AtanDown ^ 2)) = N3.frac (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P02AtanP5 * (q11EdgeS002G038082P02AtanDown ^ 2)) = q11EdgeS002G038082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P02AtanDown ^ 2) 5 q11EdgeS002G038082P02AtanP5 q11EdgeS002G038082P02AtanP6 q11EdgeS002G038082P02AtanP5_exact hBridge19
def q11EdgeS002G038082P02AtanSeries : QI := ⟨((3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Rat) / (5005 * 2 ^ 481)), ((3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G038082P02AtanShifted : QI := ⟨((3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Rat) / (5005 * 2 ^ 481)), ((3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G038082P02AtanPositive : QI := ⟨((871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571 : Rat) / (95462799072265625 * 2 ^ 481)), ((871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G038082P02AtanValue : QI := ⟨((200859470137 : Rat) / 137438953472), ((803437880549 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ae84eed87f0350c7 : q11EdgeS002G038082P02AtanSeries.lo = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63a69de50369e9b6 : q11EdgeS002G038082P02AtanSeries.hi = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanSeries_exact : atser q11EdgeS002G038082P02AtanRatio = q11EdgeS002G038082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P02AtanRatio q11EdgeS002G038082P02AtanDown q11EdgeS002G038082P02AtanUp q11EdgeS002G038082P02AtanH0 q11EdgeS002G038082P02AtanP6 q11EdgeS002G038082P02AtanSeries
    q11EdgeS002G038082P02AtanDown_exact q11EdgeS002G038082P02AtanUp_exact q11EdgeS002G038082P02AtanH0_exact q11EdgeS002G038082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P02AtanDown = N3.frac (15089325753) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G038082P02AtanUp = N3.frac (120714606025) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P02AtanH0 = N3.frac (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2ea670d66351b384
  have hBridge7 : q11EdgeS002G038082P02AtanP6 = N3.frac (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f1f29749227bba26
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (15089325753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15089325753 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15089325753 : Int) * (922195975295670197339774151090595390488796427746972328510206163348351594913331048676132451443003181988999707515533 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (13915315479341908098113646189255034061805687195176793324367429983951606431224349995803261955997929925647559049323599744421349 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanH0) = N3.frac (13915315479341908098113646189255034061805687195176793324367429983951606431224349995803261955997929925647559049323599744421349) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15089325753 : Int) * (139327874510179424303343369393042437056791418548846852556957413247074298555427601736753888314778219272799784367087764529441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2102363684957202647791153187784227224502924275458516700740691395033341565096824408813427973571068754556538718663144210925294007994073 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanP6) = N3.frac (2102363684957202647791153187784227224502924275458516700740691395033341565096824408813427973571068754556538718663144210925294007994073) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2102363684957202647791153187784227224502924275458516700740691395033341565096824408813427973571068754556538718663144210925294007994073 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2102363684957202647791153187784227224502924275458516700740691395033341565096824408813427973571068754556538718663144210925294007994073 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanP6) / (13 : Rat)) = N3.frac (2102363684957202647791153187784227224502924275458516700740691395033341565096824408813427973571068754556538718663144210925294007994073) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13915315479341908098113646189255034061805687195176793324367429983951606431224349995803261955997929925647559049323599744421349 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2102363684957202647791153187784227224502924275458516700740691395033341565096824408813427973571068754556538718663144210925294007994073 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanH0) - ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanP6) / (13 : Rat))) = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13915315479341908098113646189255034061805687195176793324367429983951606431224349995803261955997929925647559049323599744421349 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2102363684957202647791153187784227224502924275458516700740691395033341565096824408813427973571068754556538718663144210925294007994073 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3417087409747281051673770150703026275232668963167950447575062970917534174877929742429345418124442364406169390846282035840670476875715876011496705113 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanH0) + ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanP6) / (13 : Rat))) = N3.frac (3417087409747281051673770150703026275232668963167950447575062970917534174877929742429345418124442364406169390846282035840670476875715876011496705113) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((120714606025 : Int) * 137438953472 - (15089325753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G038082P02AtanUp - q11EdgeS002G038082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3417087409747281051673770150703026275232668963167950447575062970917534174877929742429345418124442364406169390846282035840670476875715876011496705113 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanH0) + ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P02AtanUp - q11EdgeS002G038082P02AtanDown)) = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082P02AtanSeries.lo = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae84eed87f0350c7
  have hBridge52 : q11EdgeS002G038082P02AtanSeries.hi = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63a69de50369e9b6
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanH0) - ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanP6) / (13 : Rat))) = q11EdgeS002G038082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanH0) + ((q11EdgeS002G038082P02AtanDown * q11EdgeS002G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P02AtanUp - q11EdgeS002G038082P02AtanDown)) = q11EdgeS002G038082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_94afa9f7319afc3c : q11EdgeS002G038082P02AtanShifted.lo = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8852c43c152fcc78 : q11EdgeS002G038082P02AtanShifted.hi = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanShifted_exact : atanS q11EdgeS002G038082P02AtanReduced = q11EdgeS002G038082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P02AtanReduced q11EdgeS002G038082P02AtanRatio q11EdgeS002G038082P02AtanIndex q11EdgeS002G038082P02AtanSeries q11EdgeS002G038082P02AtanShifted
    q11EdgeS002G038082P02AtanIndex_exact q11EdgeS002G038082P02AtanRatio_exact q11EdgeS002G038082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P02AtanSeries.lo = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae84eed87f0350c7
  have hBridge5 : q11EdgeS002G038082P02AtanSeries.hi = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63a69de50369e9b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082P02AtanSeries.lo) = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082P02AtanSeries.hi) = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082P02AtanShifted.lo = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94afa9f7319afc3c
  have hBridge17 : q11EdgeS002G038082P02AtanShifted.hi = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8852c43c152fcc78
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082P02AtanSeries.lo) = q11EdgeS002G038082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082P02AtanSeries.hi) = q11EdgeS002G038082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5ea5b097ef748de0 : q11EdgeS002G038082P02AtanPositive.lo = N3.frac (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba8c7cbd17eda204 : q11EdgeS002G038082P02AtanPositive.hi = N3.frac (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P02AtanPositive_exact : atanP q11EdgeS002G038082P02AtanMagnitude = q11EdgeS002G038082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P02AtanMagnitude q11EdgeS002G038082P02AtanReduced q11EdgeS002G038082P02AtanShifted q11EdgeS002G038082P02AtanPositive
    q11EdgeS002G038082P02AtanReduced_exact q11EdgeS002G038082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P02AtanMagnitude = N3.frac (2376248972746115183309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (2376248972746115183309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115362274221115183308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P02AtanShifted.lo = N3.frac (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94afa9f7319afc3c
  have hBridge24 : q11EdgeS002G038082P02AtanShifted.hi = N3.frac (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8852c43c152fcc78
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3417087409775701581479235092009271319439539765468262752342563181009009631494328958343466954110751631662594286515279039126915494223820100082990582873 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P02AtanShifted.hi) = N3.frac (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3417087409745662231636353104664227087278075108205083195882959913057963842503754069424220863329656024866519667905273501027299855833303399625341268903 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P02AtanShifted.lo) = N3.frac (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P02AtanPositive.lo = N3.frac (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5ea5b097ef748de0
  have hBridge46 : q11EdgeS002G038082P02AtanPositive.hi = N3.frac (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba8c7cbd17eda204
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P02AtanShifted.hi) = q11EdgeS002G038082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P02AtanShifted.lo) = q11EdgeS002G038082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P02AtanValue_exact : atanI q11EdgeS002G038082P02AtanArgument = q11EdgeS002G038082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P02AtanArgument q11EdgeS002G038082P02AtanMagnitude q11EdgeS002G038082P02AtanPositive q11EdgeS002G038082P02AtanValue
    q11EdgeS002G038082P02AtanMagnitude_exact q11EdgeS002G038082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P02AtanArgument = N3.frac (2376248972746115183309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (2376248972746115183309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376248972746115183309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P02AtanPositive.lo = N3.frac (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5ea5b097ef748de0
  have hBridge10 : q11EdgeS002G038082P02AtanPositive.hi = N3.frac (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba8c7cbd17eda204
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1606875761096 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 271489460076712637080480109420720263970478033505375323910909598822557704114986682813656538185732745084227463009952694245262285396008921471192468599329765873156096 rfl
  have hInt13 : (871052941549701233060454976444936914435584069475019207965492966878011659261290850060719672729010254550977067428425278567618247886666751665487790965992036643546571 : Int) * 1099511627776 < ((1606875761096 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324532249149191488822263960064554903886567472172350682026669769117390780412331391553947986267727082936056571347600411970852411803806365850202731400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P02AtanPositive.lo) = N3.frac (1606875761096) 1099511627776 := root129_rdn_cert (1606875761096 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1606875761098 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 305438580144468964928116067477447271725774611080207131963153869887004973519646316384693383006441065154276832327288511660324013258021848860362947045711621990121471 rfl
  have hInt17 : (871052941550274188191969058443539965494202874380230228054877438866526132129086330688704596021342424581248520123667842029993220731613481362401824572573693646559797 : Int) * 1099511627776 ≤ (1606875761098 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 290583129081435160974628002007827896131270894597518873974425498052943511007671757982911141447018762866007202030264594555790683941793438461032252954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G038082P02AtanPositive.hi) = N3.frac (1606875761098) 1099511627776 := root129_rup_cert (1606875761098 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P02AtanValue.lo = N3.frac (200859470137) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G038082P02AtanValue.hi = N3.frac (803437880549) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606875761096 : Int) * 137438953472 = (200859470137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P02AtanPositive.lo) = q11EdgeS002G038082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606875761098 : Int) * 549755813888 = (803437880549 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P02AtanPositive.hi) = q11EdgeS002G038082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P02 : EV := ⟨⟨((-413451580269 : Rat) / 1099511627776), ((-413451580265 : Rat) / 1099511627776)⟩, ⟨((1407591156857 : Rat) / 2199023255552), ((1407591156859 : Rat) / 2199023255552)⟩, ⟨((200859470137 : Rat) / 137438953472), ((803437880549 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G038082P02AtU_exact : edge q11EdgeS002G038082P02U q11EdgeS002G038082Y = q11EdgeS002G038082P02 := by
  refine q11Edge082_exact q11EdgeS002G038082P02U q11EdgeS002G038082Y q11EdgeS002G038082P02LogArgument q11EdgeS002G038082P02AtanArgument q11EdgeS002G038082P02LogValue q11EdgeS002G038082P02AtanValue q11EdgeS002G038082P02
    q11EdgeS002G038082P02LogArgument_exact q11EdgeS002G038082P02AtanArgument_exact q11EdgeS002G038082P02LogValue_exact q11EdgeS002G038082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P02U = N3.frac (2376248972746115183309) (1260383001005667205000) := rfl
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
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (2376248972746115183309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376248972746115183309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P02LogValue.lo = N3.frac (1407591156857) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082P02LogValue.hi = N3.frac (1407591156859) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1407591156857 : Int) * (2199023255552 : Int) = (1407591156857 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.lo) = N3.frac (1407591156857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1407591156859 : Int) * (2199023255552 : Int) = (1407591156859 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.hi) = N3.frac (1407591156859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P02AtanValue.lo = N3.frac (200859470137) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G038082P02AtanValue.hi = N3.frac (803437880549) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1407591156857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-791432098695 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.lo) - (1 : Rat)) = N3.frac (-791432098695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (554322306022776397428196114432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2376248972746115183309 : Int) * (-791432098695 : Int) * (554322306022776397428196114432000 : Int) = (-376127942304459159386889300936351 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.lo) - (1 : Rat))) = N3.frac (-376127942304459159386889300936351) (554322306022776397428196114432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541330376975367575613472768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (200859470137 : Int) * (541330376975367575613472768 : Int) = (163754887598508623274765625 : Int) * 252076600201133441 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.lo) = N3.frac (163754887598508623274765625) (541330376975367575613472768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (554322306022776397428196114432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541330376975367575613472768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554322306022776397428196114432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-376127942304459159386889300936351 : Int) * 541330376975367575613472768 + (163754887598508623274765625 : Int) * 554322306022776397428196114432000) * (554322306022776397428196114432000 : Int) = (-208442937403586329153529300936351 : Int) * 554322306022776397428196114432000 * 541330376975367575613472768 := rfl
  have hBridge57 : ((q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.lo)) = N3.frac (-208442937403586329153529300936351) (554322306022776397428196114432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1407591156859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-791432098693 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.hi) - (1 : Rat)) = N3.frac (-791432098693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2376248972746115183309 : Int) * (-791432098693 : Int) * (2771611530113881987140980572160000 : Int) = (-1880639711517543298988954274315137 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1880639711517543298988954274315137) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (803437880549 : Int) * (2165321507901470302453891072 : Int) = (655019550394849764031953125 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.hi) = N3.frac (655019550394849764031953125) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1880639711517543298988954274315137 : Int) * 2165321507901470302453891072 + (655019550394849764031953125 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (-1042214687012135601028054274315137 : Int) * 2771611530113881987140980572160000 * 2165321507901470302453891072 := rfl
  have hBridge77 : ((q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.hi)) = N3.frac (-1042214687012135601028054274315137) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554322306022776397428196114432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-413451580269 : Int) * 554322306022776397428196114432000 ≤ (-208442937403586329153529300936351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445037995784945082117308362522624 rfl
  have hInt80 : (-208442937403586329153529300936351 : Int) * 1099511627776 < ((-413451580269 : Int)+1) * 554322306022776397428196114432000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109284310237831315310887751909375 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.lo))) = N3.frac (-413451580269) 1099511627776 := root129_rdn_cert (-413451580269 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-413451580265 : Int)-1) * 2771611530113881987140980572160000 < (-1042214687012135601028054274315137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283173974874654694046134528114687 rfl
  have hInt84 : (-1042214687012135601028054274315137 : Int) * 1099511627776 ≤ (-413451580265 : Int) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2488437555239227293094846044045312 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.hi))) = N3.frac (-413451580265) 1099511627776 := root129_rup_cert (-413451580265 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P02.g.lo = N3.frac (-413451580269) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-413451580269 : Int) * 1099511627776 = (-413451580269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.lo))) = q11EdgeS002G038082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P02.g.hi = N3.frac (-413451580265) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-413451580265 : Int) * 1099511627776 = (-413451580265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P02AtanValue.hi))) = q11EdgeS002G038082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P02.l.lo = N3.frac (1407591156857) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1407591156857 : Int) * 2199023255552 = (1407591156857 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.lo) = q11EdgeS002G038082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P02.l.hi = N3.frac (1407591156859) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1407591156859 : Int) * 2199023255552 = (1407591156859 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P02LogValue.hi) = q11EdgeS002G038082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P02.a.lo = N3.frac (200859470137) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200859470137 : Int) * 137438953472 = (200859470137 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G038082P02AtanValue.lo = q11EdgeS002G038082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P02.a.hi = N3.frac (803437880549) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803437880549 : Int) * 549755813888 = (803437880549 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G038082P02AtanValue.hi = q11EdgeS002G038082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P02_exact : edge (q11EdgeS002G038082X - pinnedEdge 2) q11EdgeS002G038082Y = q11EdgeS002G038082P02 := by
  rw [q11EdgeS002G038082P02U_exact]
  exact q11EdgeS002G038082P02AtU_exact

end Li2Lean.P0.Q11Data
end
