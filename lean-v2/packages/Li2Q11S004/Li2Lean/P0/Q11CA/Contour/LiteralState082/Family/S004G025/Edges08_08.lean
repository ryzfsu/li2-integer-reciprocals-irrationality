/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082P08U : Rat := ((4451456687428755080159 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082P08LogArgument : Rat := ((44731557860790028343704334065228150515465281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082P08AtanArgument : Rat := ((4451456687428755080159 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082P08U_exact : q11EdgeS004G025082X - pinnedEdge 8 = q11EdgeS004G025082P08U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (40 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (4451456687428755080159 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 8) = N3.frac (4451456687428755080159) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P08U = N3.frac (4451456687428755080159) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4451456687428755080159 : Int) * 5950252330075164205000 = (4451456687428755080159 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 8) = q11EdgeS004G025082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P08LogArgument_exact : q11EdgeS004G025082P08U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P08LogArgument := by
  have hBridge1 : q11EdgeS004G025082P08U = N3.frac (4451456687428755080159) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4451456687428755080159 : Int) * (4451456687428755080159 : Int) * (35405502791564920871873344957713282025000000 : Int) = (19815466640054185306501834065228150515465281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082P08U * q11EdgeS004G025082P08U) = N3.frac (19815466640054185306501834065228150515465281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08U ^ 2) = (q11EdgeS004G025082P08U * q11EdgeS004G025082P08U) := pow_two q11EdgeS004G025082P08U
  have hBridge8 : (q11EdgeS004G025082P08U ^ 2) = N3.frac (19815466640054185306501834065228150515465281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19815466640054185306501834065228150515465281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (44731557860790028343704334065228150515465281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P08U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P08LogArgument = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44731557860790028343704334065228150515465281 : Int) * 35405502791564920871873344957713282025000000 = (44731557860790028343704334065228150515465281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082P08U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P08AtanArgument_exact : q11EdgeS004G025082P08U / q11EdgeS004G025082Y = q11EdgeS004G025082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P08U = N3.frac (4451456687428755080159) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4451456687428755080159 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (4451456687428755080159 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P08U / q11EdgeS004G025082Y) = N3.frac (4451456687428755080159) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P08AtanArgument = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4451456687428755080159 : Int) * 4991602069550000000000 = (4451456687428755080159 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P08U / q11EdgeS004G025082Y) = q11EdgeS004G025082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P08LogK : Int := 0
def q11EdgeS004G025082P08LogDown : Rat := ((694565309325 : Rat) / 549755813888)
def q11EdgeS004G025082P08LogUp : Rat := ((1389130618651 : Rat) / 1099511627776)
def q11EdgeS004G025082P08LogY : Rat := ((144809495437 : Rat) / 1244321123213)
theorem q11EdgeS004G025082P08LogK_exact : logRed q11EdgeS004G025082P08LogArgument = q11EdgeS004G025082P08LogK := by
  have hBridge1 : q11EdgeS004G025082P08LogArgument = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10687256918642271144263734732726714606178879 : Int) * 44731557860790028343704334065228150515465281 + (13502354536348195262566253293673704653426968 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P08LogArgument.num = (44731557860790028343704334065228150515465281 : Int) ∧ q11EdgeS004G025082P08LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (-10687256918642271144263734732726714606178879) (13502354536348195262566253293673704653426968) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 44731557860790028343704334065228150515465281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (44731557860790028343704334065228150515465281 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 44731557860790028343704334065228150515465281 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70811005583129841743746689915426564050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44731557860790028343704334065228150515465281 : Int) * 1 * (70811005583129841743746689915426564050000000 : Int) = (44731557860790028343704334065228150515465281 : Int) * 35405502791564920871873344957713282025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P08LogArgument / pow2z (1 : Int)) = N3.frac (44731557860790028343704334065228150515465281) (70811005583129841743746689915426564050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (70811005583129841743746689915426564050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70811005583129841743746689915426564049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (44731557860790028343704334065228150515465281 : Int) * 3 ≤ (4 : Int) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149049348750149281943873757466021804653604157 rfl
  have hBridge42 : (q11EdgeS004G025082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (70811005583129841743746689915426564050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70811005583129841743746689915426564049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (44731557860790028343704334065228150515465281 : Int) * 3 < (2 : Int) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7427337583889598456380377635168676553604156 rfl
  have hBridge46 : (q11EdgeS004G025082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44731557860790028343704334065228150515465281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G025082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G025082P08LogDown_exact : rdn (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK) = q11EdgeS004G025082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogArgument = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44731557860790028343704334065228150515465281 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (44731557860790028343704334065228150515465281 : Int) * 35405502791564920871873344957713282025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK) = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35405502791564920871873344957713282025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1389130618650 : Int) * 35405502791564920871873344957713282025000000 ≤ (44731557860790028343704334065228150515465281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12691937151812484171981585366989808073245056 rfl
  have hInt18 : (44731557860790028343704334065228150515465281 : Int) * 1099511627776 < ((1389130618650 : Int)+1) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22713565639752436699891759590723473951754943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK)) = N3.frac (1389130618650) 1099511627776 := root129_rdn_cert (1389130618650 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P08LogDown = N3.frac (694565309325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1389130618650 : Int) * 549755813888 = (694565309325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK)) = q11EdgeS004G025082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P08LogUp_exact : rup (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK) = q11EdgeS004G025082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogArgument = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44731557860790028343704334065228150515465281 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (44731557860790028343704334065228150515465281 : Int) * 35405502791564920871873344957713282025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK) = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35405502791564920871873344957713282025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1389130618651 : Int)-1) * 35405502791564920871873344957713282025000000 < (44731557860790028343704334065228150515465281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12691937151812484171981585366989808073245055 rfl
  have hInt18 : (44731557860790028343704334065228150515465281 : Int) * 1099511627776 ≤ (1389130618651 : Int) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22713565639752436699891759590723473951754944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK)) = N3.frac (1389130618651) 1099511627776 := root129_rup_cert (1389130618651 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P08LogUp = N3.frac (1389130618651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1389130618651 : Int) * 1099511627776 = (1389130618651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P08LogArgument / pow2z q11EdgeS004G025082P08LogK)) = q11EdgeS004G025082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P08LogY_exact : logCoordinate q11EdgeS004G025082P08LogDown = q11EdgeS004G025082P08LogY := by
  have hBridge1 : q11EdgeS004G025082P08LogDown = N3.frac (694565309325) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((694565309325 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (144809495437 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P08LogDown - (1 : Rat)) = N3.frac (144809495437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((694565309325 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1244321123213 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P08LogDown + (1 : Rat)) = N3.frac (1244321123213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144809495437 : Int) * 549755813888 * (1244321123213 : Int) = (144809495437 : Int) * 549755813888 * (1244321123213 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P08LogDown - (1 : Rat)) / (q11EdgeS004G025082P08LogDown + (1 : Rat))) = N3.frac (144809495437) (1244321123213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P08LogDown = ((q11EdgeS004G025082P08LogDown - (1 : Rat)) / (q11EdgeS004G025082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P08LogDown = N3.frac (144809495437) (1244321123213) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt23 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144809495437 : Int) * 1244321123213 = (144809495437 : Int) * 1244321123213 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P08LogDown = q11EdgeS004G025082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P08LogH0 : Rat := ((4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556 : Rat) / 4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255)
def q11EdgeS004G025082P08LogH1 : Rat := ((956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829 : Rat) / 2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895)
def q11EdgeS004G025082P08LogH2 : Rat := ((371069686041595258482886602153851395497765286329529572682120545254646583456 : Rat) / 1837384467694250217053801094787115685590190958669593333783601701614145142455)
def q11EdgeS004G025082P08LogH3 : Rat := ((34266366121021981144397756531623298926975956133097 : Rat) / 237336803631431526840194192488470829767849504945939)
def q11EdgeS004G025082P08LogH4 : Rat := ((17220413744133147916265780 : Rat) / 153285170709732130816893531)
def q11EdgeS004G025082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P08LogP1 : Rat := ((20969789968718523820969 : Rat) / 1548335057674061927443369)
def q11EdgeS004G025082P08LogP2 : Rat := ((439732091332168028249965804959283891564098961 : Rat) / 2397341450822540675153476691802735654220702070161)
def q11EdgeS004G025082P08LogP3 : Rat := ((9221089597740914856953152190219140162207778692573671499241362913209 : Rat) / 3711887813523737812229901201590132698162001936706249159158791316392212409)
def q11EdgeS004G025082P08LogP4 : Rat := ((193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521 : Rat) / 5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921)
def q11EdgeS004G025082P08LogP5 : Rat := ((4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849 : Rat) / 8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849)
def q11EdgeS004G025082P08LogP6 : Rat := ((85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681 : Rat) / 13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281)
theorem q11EdgeS004G025082P08LogH6_exact : hsum (q11EdgeS004G025082P08LogY ^ 2) 6 0 = q11EdgeS004G025082P08LogH6 := by
  have hBridge1 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt2 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge6 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge8 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P08LogH5_exact : hsum (q11EdgeS004G025082P08LogY ^ 2) 5 1 = q11EdgeS004G025082P08LogH5 := by
  have hBridge1 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt2 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge6 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge8 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20969789968718523820969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1548335057674061927443369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH6)) = q11EdgeS004G025082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 5 0 q11EdgeS004G025082P08LogH6 q11EdgeS004G025082P08LogH5 q11EdgeS004G025082P08LogH6_exact hBridge32
theorem q11EdgeS004G025082P08LogH4_exact : hsum (q11EdgeS004G025082P08LogY ^ 2) 4 2 = q11EdgeS004G025082P08LogH4 := by
  have hBridge1 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt2 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge6 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge8 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogH4 = N3.frac (17220413744133147916265780) (153285170709732130816893531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17031685634414681201877059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20969789968718523820969 : Int) * (1 : Int) * (17031685634414681201877059 : Int) = (20969789968718523820969 : Int) * 1548335057674061927443369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH5) = N3.frac (20969789968718523820969) (17031685634414681201877059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17031685634414681201877059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153285170709732130816893531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17031685634414681201877059 + (20969789968718523820969 : Int) * 9) * (153285170709732130816893531 : Int) = (17220413744133147916265780 : Int) * 9 * 17031685634414681201877059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH5)) = N3.frac (17220413744133147916265780) (153285170709732130816893531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153285170709732130816893531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153285170709732130816893531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17220413744133147916265780 : Int) * 153285170709732130816893531 = (17220413744133147916265780 : Int) * 153285170709732130816893531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH5)) = q11EdgeS004G025082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 4 1 q11EdgeS004G025082P08LogH5 q11EdgeS004G025082P08LogH4 q11EdgeS004G025082P08LogH5_exact hBridge32
theorem q11EdgeS004G025082P08LogH3_exact : hsum (q11EdgeS004G025082P08LogY ^ 2) 3 3 = q11EdgeS004G025082P08LogH3 := by
  have hBridge1 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt2 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge6 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge8 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogH3 = N3.frac (34266366121021981144397756531623298926975956133097) (237336803631431526840194192488470829767849504945939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P08LogH4 = N3.frac (17220413744133147916265780) (153285170709732130816893531) := rfl
  have hInt19 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153285170709732130816893531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237336803631431526840194192488470829767849504945939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20969789968718523820969 : Int) * (17220413744133147916265780 : Int) * (237336803631431526840194192488470829767849504945939 : Int) = (361108459388905881512871890413180388711741140820 : Int) * 1548335057674061927443369 * 153285170709732130816893531 := rfl
  have hBridge23 : ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH4) = N3.frac (361108459388905881512871890413180388711741140820) (237336803631431526840194192488470829767849504945939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237336803631431526840194192488470829767849504945939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237336803631431526840194192488470829767849504945939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237336803631431526840194192488470829767849504945939 + (361108459388905881512871890413180388711741140820 : Int) * 7) * (237336803631431526840194192488470829767849504945939 : Int) = (34266366121021981144397756531623298926975956133097 : Int) * 7 * 237336803631431526840194192488470829767849504945939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH4)) = N3.frac (34266366121021981144397756531623298926975956133097) (237336803631431526840194192488470829767849504945939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237336803631431526840194192488470829767849504945939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237336803631431526840194192488470829767849504945939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34266366121021981144397756531623298926975956133097 : Int) * 237336803631431526840194192488470829767849504945939 = (34266366121021981144397756531623298926975956133097 : Int) * 237336803631431526840194192488470829767849504945939 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH4)) = q11EdgeS004G025082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 3 2 q11EdgeS004G025082P08LogH4 q11EdgeS004G025082P08LogH3 q11EdgeS004G025082P08LogH4_exact hBridge32
theorem q11EdgeS004G025082P08LogH2_exact : hsum (q11EdgeS004G025082P08LogY ^ 2) 2 4 = q11EdgeS004G025082P08LogH2 := by
  have hBridge1 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt2 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge6 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge8 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogH2 = N3.frac (371069686041595258482886602153851395497765286329529572682120545254646583456) (1837384467694250217053801094787115685590190958669593333783601701614145142455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P08LogH3 = N3.frac (34266366121021981144397756531623298926975956133097) (237336803631431526840194192488470829767849504945939) := rfl
  have hInt19 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237336803631431526840194192488470829767849504945939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (367476893538850043410760218957423137118038191733918666756720340322829028491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20969789968718523820969 : Int) * (34266366121021981144397756531623298926975956133097 : Int) * (367476893538850043410760218957423137118038191733918666756720340322829028491 : Int) = (718558500549043014425276639285651675945418919122181185080040986363510993 : Int) * 1548335057674061927443369 * 237336803631431526840194192488470829767849504945939 := rfl
  have hBridge23 : ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH3) = N3.frac (718558500549043014425276639285651675945418919122181185080040986363510993) (367476893538850043410760218957423137118038191733918666756720340322829028491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367476893538850043410760218957423137118038191733918666756720340322829028491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1837384467694250217053801094787115685590190958669593333783601701614145142455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 367476893538850043410760218957423137118038191733918666756720340322829028491 + (718558500549043014425276639285651675945418919122181185080040986363510993 : Int) * 5) * (1837384467694250217053801094787115685590190958669593333783601701614145142455 : Int) = (371069686041595258482886602153851395497765286329529572682120545254646583456 : Int) * 5 * 367476893538850043410760218957423137118038191733918666756720340322829028491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH3)) = N3.frac (371069686041595258482886602153851395497765286329529572682120545254646583456) (1837384467694250217053801094787115685590190958669593333783601701614145142455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1837384467694250217053801094787115685590190958669593333783601701614145142455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1837384467694250217053801094787115685590190958669593333783601701614145142455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371069686041595258482886602153851395497765286329529572682120545254646583456 : Int) * 1837384467694250217053801094787115685590190958669593333783601701614145142455 = (371069686041595258482886602153851395497765286329529572682120545254646583456 : Int) * 1837384467694250217053801094787115685590190958669593333783601701614145142455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH3)) = q11EdgeS004G025082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 2 3 q11EdgeS004G025082P08LogH3 q11EdgeS004G025082P08LogH2 q11EdgeS004G025082P08LogH3_exact hBridge32
theorem q11EdgeS004G025082P08LogH1_exact : hsum (q11EdgeS004G025082P08LogY ^ 2) 1 5 = q11EdgeS004G025082P08LogH1 := by
  have hBridge1 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt2 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge6 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge8 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogH1 = N3.frac (956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829) (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P08LogH2 = N3.frac (371069686041595258482886602153851395497765286329529572682120545254646583456) (1837384467694250217053801094787115685590190958669593333783601701614145142455) := rfl
  have hInt19 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1837384467694250217053801094787115685590190958669593333783601701614145142455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20969789968718523820969 : Int) * (371069686041595258482886602153851395497765286329529572682120545254646583456 : Int) * (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) = (7781253380050576290711176599320757077348161517584083892623080192667416986946929913654506461288864 : Int) * 1548335057674061927443369 * 1837384467694250217053801094787115685590190958669593333783601701614145142455 := rfl
  have hBridge23 : ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH2) = N3.frac (7781253380050576290711176599320757077348161517584083892623080192667416986946929913654506461288864) (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 + (7781253380050576290711176599320757077348161517584083892623080192667416986946929913654506461288864 : Int) * 3) * (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) = (956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829 : Int) * 3 * 2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH2)) = N3.frac (956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829) (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829 : Int) * 2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 = (956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829 : Int) * 2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH2)) = q11EdgeS004G025082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 1 4 q11EdgeS004G025082P08LogH2 q11EdgeS004G025082P08LogH1 q11EdgeS004G025082P08LogH2_exact hBridge32
theorem q11EdgeS004G025082P08LogH0_exact : hsum (q11EdgeS004G025082P08LogY ^ 2) 0 6 = q11EdgeS004G025082P08LogH0 := by
  have hBridge1 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt2 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge6 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge8 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P08LogH0 = N3.frac (4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556) (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P08LogH1 = N3.frac (956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829) (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895) := rfl
  have hInt19 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20969789968718523820969 : Int) * (956076848632318071004962627382139630752588824193613544870587673647648117635662574233277415944665829 : Int) * (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) = (20048730709774001996364270404051146928118521768799185901944329451628677049884221843453992715695501838532939488126927968301 : Int) * 1548335057674061927443369 * 2844886785756802484142754352348456621025721988028088382933893780364942101946146932958868728450130895 := rfl
  have hBridge23 : ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH1) = N3.frac (20048730709774001996364270404051146928118521768799185901944329451628677049884221843453992715695501838532939488126927968301) (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 + (20048730709774001996364270404051146928118521768799185901944329451628677049884221843453992715695501838532939488126927968301 : Int) * 1) * (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) = (4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556 : Int) * 1 * 4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH1)) = N3.frac (4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556) (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556 : Int) * 4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 = (4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556 : Int) * 4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P08LogY ^ 2) * q11EdgeS004G025082P08LogH1)) = q11EdgeS004G025082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 0 5 q11EdgeS004G025082P08LogH1 q11EdgeS004G025082P08LogH0 q11EdgeS004G025082P08LogH1_exact hBridge32
theorem q11EdgeS004G025082P08LogP0_exact : (q11EdgeS004G025082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P08LogP0 := by
  have hBridge1 : q11EdgeS004G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P08LogP1_exact : (q11EdgeS004G025082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P08LogP1 := by
  have hBridge1 : q11EdgeS004G025082P08LogP1 = N3.frac (20969789968718523820969) (1548335057674061927443369) := rfl
  have hBridge2 : q11EdgeS004G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt4 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge8 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge10 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20969789968718523820969 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1 * 1548335057674061927443369 := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogP0 * (q11EdgeS004G025082P08LogY ^ 2)) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20969789968718523820969 : Int) * 1548335057674061927443369 = (20969789968718523820969 : Int) * 1548335057674061927443369 := rfl
  have hBridge19 : (q11EdgeS004G025082P08LogP0 * (q11EdgeS004G025082P08LogY ^ 2)) = q11EdgeS004G025082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 0 q11EdgeS004G025082P08LogP0 q11EdgeS004G025082P08LogP1 q11EdgeS004G025082P08LogP0_exact hBridge19
theorem q11EdgeS004G025082P08LogP2_exact : (q11EdgeS004G025082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P08LogP2 := by
  have hBridge1 : q11EdgeS004G025082P08LogP2 = N3.frac (439732091332168028249965804959283891564098961) (2397341450822540675153476691802735654220702070161) := rfl
  have hBridge2 : q11EdgeS004G025082P08LogP1 = N3.frac (20969789968718523820969) (1548335057674061927443369) := rfl
  have hBridge3 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt4 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge8 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge10 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge9.trans hBridge8
  have hInt11 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2397341450822540675153476691802735654220702070161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20969789968718523820969 : Int) * (20969789968718523820969 : Int) * (2397341450822540675153476691802735654220702070161 : Int) = (439732091332168028249965804959283891564098961 : Int) * 1548335057674061927443369 * 1548335057674061927443369 := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogP1 * (q11EdgeS004G025082P08LogY ^ 2)) = N3.frac (439732091332168028249965804959283891564098961) (2397341450822540675153476691802735654220702070161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2397341450822540675153476691802735654220702070161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2397341450822540675153476691802735654220702070161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (439732091332168028249965804959283891564098961 : Int) * 2397341450822540675153476691802735654220702070161 = (439732091332168028249965804959283891564098961 : Int) * 2397341450822540675153476691802735654220702070161 := rfl
  have hBridge19 : (q11EdgeS004G025082P08LogP1 * (q11EdgeS004G025082P08LogY ^ 2)) = q11EdgeS004G025082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 1 q11EdgeS004G025082P08LogP1 q11EdgeS004G025082P08LogP2 q11EdgeS004G025082P08LogP1_exact hBridge19
theorem q11EdgeS004G025082P08LogP3_exact : (q11EdgeS004G025082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P08LogP3 := by
  have hBridge1 : q11EdgeS004G025082P08LogP3 = N3.frac (9221089597740914856953152190219140162207778692573671499241362913209) (3711887813523737812229901201590132698162001936706249159158791316392212409) := rfl
  have hBridge2 : q11EdgeS004G025082P08LogP2 = N3.frac (439732091332168028249965804959283891564098961) (2397341450822540675153476691802735654220702070161) := rfl
  have hBridge3 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt4 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge8 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge10 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge9.trans hBridge8
  have hInt11 : (2397341450822540675153476691802735654220702070161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711887813523737812229901201590132698162001936706249159158791316392212409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (439732091332168028249965804959283891564098961 : Int) * (20969789968718523820969 : Int) * (3711887813523737812229901201590132698162001936706249159158791316392212409 : Int) = (9221089597740914856953152190219140162207778692573671499241362913209 : Int) * 2397341450822540675153476691802735654220702070161 * 1548335057674061927443369 := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogP2 * (q11EdgeS004G025082P08LogY ^ 2)) = N3.frac (9221089597740914856953152190219140162207778692573671499241362913209) (3711887813523737812229901201590132698162001936706249159158791316392212409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711887813523737812229901201590132698162001936706249159158791316392212409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711887813523737812229901201590132698162001936706249159158791316392212409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9221089597740914856953152190219140162207778692573671499241362913209 : Int) * 3711887813523737812229901201590132698162001936706249159158791316392212409 = (9221089597740914856953152190219140162207778692573671499241362913209 : Int) * 3711887813523737812229901201590132698162001936706249159158791316392212409 := rfl
  have hBridge19 : (q11EdgeS004G025082P08LogP2 * (q11EdgeS004G025082P08LogY ^ 2)) = q11EdgeS004G025082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 2 q11EdgeS004G025082P08LogP2 q11EdgeS004G025082P08LogP3 q11EdgeS004G025082P08LogP2_exact hBridge19
theorem q11EdgeS004G025082P08LogP4_exact : (q11EdgeS004G025082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P08LogP4 := by
  have hBridge1 : q11EdgeS004G025082P08LogP4 = N3.frac (193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521) (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921) := rfl
  have hBridge2 : q11EdgeS004G025082P08LogP3 = N3.frac (9221089597740914856953152190219140162207778692573671499241362913209) (3711887813523737812229901201590132698162001936706249159158791316392212409) := rfl
  have hBridge3 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt4 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge8 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge10 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge9.trans hBridge8
  have hInt11 : (3711887813523737812229901201590132698162001936706249159158791316392212409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9221089597740914856953152190219140162207778692573671499241362913209 : Int) * (20969789968718523820969 : Int) * (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 : Int) = (193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521 : Int) * 3711887813523737812229901201590132698162001936706249159158791316392212409 * 1548335057674061927443369 := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogP3 * (q11EdgeS004G025082P08LogY ^ 2)) = N3.frac (193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521) (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521 : Int) * 5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 = (193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521 : Int) * 5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 := rfl
  have hBridge19 : (q11EdgeS004G025082P08LogP3 * (q11EdgeS004G025082P08LogY ^ 2)) = q11EdgeS004G025082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 3 q11EdgeS004G025082P08LogP3 q11EdgeS004G025082P08LogP4 q11EdgeS004G025082P08LogP3_exact hBridge19
theorem q11EdgeS004G025082P08LogP5_exact : (q11EdgeS004G025082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P08LogP5 := by
  have hBridge1 : q11EdgeS004G025082P08LogP5 = N3.frac (4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849) (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849) := rfl
  have hBridge2 : q11EdgeS004G025082P08LogP4 = N3.frac (193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521) (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921) := rfl
  have hBridge3 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt4 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge8 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge10 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge9.trans hBridge8
  have hInt11 : (5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193364312147362164361744667177958232064195798057882832302801029258221261752482139801279521 : Int) * (20969789968718523820969 : Int) * (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 : Int) = (4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849 : Int) * 5747246031831924210389402732017084082880246440460784611987664202757458791810397844361350966565921 * 1548335057674061927443369 := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogP4 * (q11EdgeS004G025082P08LogY ^ 2)) = N3.frac (4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849) (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849 : Int) * 8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 = (4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849 : Int) * 8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 := rfl
  have hBridge19 : (q11EdgeS004G025082P08LogP4 * (q11EdgeS004G025082P08LogY ^ 2)) = q11EdgeS004G025082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 4 q11EdgeS004G025082P08LogP4 q11EdgeS004G025082P08LogP5 q11EdgeS004G025082P08LogP4_exact hBridge19
theorem q11EdgeS004G025082P08LogP6_exact : (q11EdgeS004G025082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P08LogP6 := by
  have hBridge1 : q11EdgeS004G025082P08LogP6 = N3.frac (85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681) (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281) := rfl
  have hBridge2 : q11EdgeS004G025082P08LogP5 = N3.frac (4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849) (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849) := rfl
  have hBridge3 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hInt4 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge8 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge10 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge9.trans hBridge8
  have hInt11 : (8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4054809013175912516298845528497309982854654729300599277061407643735839152965465179054874577239589923784130075849 : Int) * (20969789968718523820969 : Int) * (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 : Int) = (85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681 : Int) * 8898662516163505924420836770533950239598818490283865227101062164222339360964873556285089814087892984495882098485132827849 * 1548335057674061927443369 := rfl
  have hBridge15 : (q11EdgeS004G025082P08LogP5 * (q11EdgeS004G025082P08LogY ^ 2)) = N3.frac (85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681) (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681 : Int) * 13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 = (85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681 : Int) * 13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 := rfl
  have hBridge19 : (q11EdgeS004G025082P08LogP5 * (q11EdgeS004G025082P08LogY ^ 2)) = q11EdgeS004G025082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08LogY ^ 2) 5 q11EdgeS004G025082P08LogP5 q11EdgeS004G025082P08LogP6 q11EdgeS004G025082P08LogP5_exact hBridge19
def q11EdgeS004G025082P08LogPositive : QI := ⟨((257079002581 : Rat) / 1099511627776), ((128539501293 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P08LogPositive_exact : logPos q11EdgeS004G025082P08LogArgument q11EdgeS004G025082P08LogK = q11EdgeS004G025082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P08LogArgument q11EdgeS004G025082P08LogK q11EdgeS004G025082P08LogDown q11EdgeS004G025082P08LogUp q11EdgeS004G025082P08LogY q11EdgeS004G025082P08LogH0 q11EdgeS004G025082P08LogP6 q11EdgeS004G025082P08LogPositive
    q11EdgeS004G025082P08LogDown_exact q11EdgeS004G025082P08LogUp_exact q11EdgeS004G025082P08LogY_exact q11EdgeS004G025082P08LogH0_exact q11EdgeS004G025082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P08LogDown = N3.frac (694565309325) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P08LogUp = N3.frac (1389130618651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P08LogY = N3.frac (144809495437) (1244321123213) := rfl
  have hBridge7 : q11EdgeS004G025082P08LogH0 = N3.frac (4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556) (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255) := rfl
  have hBridge8 : q11EdgeS004G025082P08LogP6 = N3.frac (85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681) (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (694565309325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694565309324 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1244321123213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1244321123212 rfl
  have hInt15 : (0 : Int) * 1244321123213 ≤ (144809495437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144809495437 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G025082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144809495437 : Int) * (4424886676210709434584678471818356515529533674459312473316970100741686660727496632204573450689202529163994578238267677753556 : Int) * (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 : Int) = (640765606947976824318022847154892430928413226270353653046950966058018704812302190661661046358109418152142332302087162780438153992523972 : Int) * 1244321123213 * 4404837945500935432588314201414305368601415152690513287415025771290057983677612410361119457973507027325461638750140749785255 := rfl
  have hBridge21 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0) = N3.frac (640765606947976824318022847154892430928413226270353653046950966058018704812302190661661046358109418152142332302087162780438153992523972) (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (640765606947976824318022847154892430928413226270353653046950966058018704812302190661661046358109418152142332302087162780438153992523972 : Int) * (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 : Int) = (1281531213895953648636045694309784861856826452540707306093901932116037409624604381323322092716218836304284664604174325560876307985047944 : Int) * 1 * 5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) = N3.frac (1281531213895953648636045694309784861856826452540707306093901932116037409624604381323322092716218836304284664604174325560876307985047944) (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17144394729709835140775401115319179345157886655041712452753319805852166748535267501289989923957005251771139726414657657707405602164529472708242176105717801853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144809495437 : Int) * (85028493369565706968975864380428866972471178090310216770774651481105999606143607388072571139052022145565584134761483916454735266677681 : Int) * (17144394729709835140775401115319179345157886655041712452753319805852166748535267501289989923957005251771139726414657657707405602164529472708242176105717801853 : Int) = (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597 : Int) * 1244321123213 * 13778111140186034974121206544712302815367513579827280694848502558008440803169962429557492874338402812388052603504668186172799767307111061773583281 := rfl
  have hBridge31 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) = N3.frac (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597) (17144394729709835140775401115319179345157886655041712452753319805852166748535267501289989923957005251771139726414657657707405602164529472708242176105717801853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1244321123213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (144809495437 : Int) * (144809495437 : Int) * (1548335057674061927443369 : Int) = (20969789968718523820969 : Int) * 1244321123213 * 1244321123213 := rfl
  have hBridge36 : (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) = N3.frac (20969789968718523820969) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G025082P08LogY ^ 2) = (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogY) := pow_two q11EdgeS004G025082P08LogY
  have hBridge38 : (q11EdgeS004G025082P08LogY ^ 2) = N3.frac (20969789968718523820969) (1548335057674061927443369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1548335057674061927443369 - (20969789968718523820969 : Int) * 1) * (1548335057674061927443369 : Int) = (1527365267705343403622400 : Int) * 1 * 1548335057674061927443369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2)) = N3.frac (1527365267705343403622400) (1548335057674061927443369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17144394729709835140775401115319179345157886655041712452753319805852166748535267501289989923957005251771139726414657657707405602164529472708242176105717801853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1548335057674061927443369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16912200570673683583745611989071968362553153490059284877475657644032116109630753179929829425453410724239337988286931265687775349596257734977320690845011148800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1527365267705343403622400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597 : Int) * 1548335057674061927443369 * (16912200570673683583745611989071968362553153490059284877475657644032116109630753179929829425453410724239337988286931265687775349596257734977320690845011148800 : Int) = (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597 : Int) * 17144394729709835140775401115319179345157886655041712452753319805852166748535267501289989923957005251771139726414657657707405602164529472708242176105717801853 * (1527365267705343403622400 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))) = N3.frac (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597) (16912200570673683583745611989071968362553153490059284877475657644032116109630753179929829425453410724239337988286931265687775349596257734977320690845011148800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16912200570673683583745611989071968362553153490059284877475657644032116109630753179929829425453410724239337988286931265687775349596257734977320690845011148800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597 : Int) * (8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 : Int) = (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597 : Int) * 1 * 16912200570673683583745611989071968362553153490059284877475657644032116109630753179929829425453410724239337988286931265687775349596257734977320690845011148800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2)))) = N3.frac (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597) (8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G025082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G025082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G025082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G025082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1389130618651 : Int) * 549755813888 - (694565309325 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G025082P08LogUp - q11EdgeS004G025082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1389130618650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (694565309325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1389130618650 : Int) = (1 : Int) * 1099511627776 * (694565309325 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G025082P08LogUp - q11EdgeS004G025082P08LogDown) / q11EdgeS004G025082P08LogDown) = N3.frac (1) (1389130618650) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1281531213895953648636045694309784861856826452540707306093901932116037409624604381323322092716218836304284664604174325560876307985047944 : Int) * 8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 - (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597 : Int) * 5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315) * (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) = (65245542185758571304531567360123521066777361495345853205284418639817028458406507362731612244134807896189948673961296574058333202474436503121380581677907438819 : Int) * 5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 * 8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) = N3.frac (65245542185758571304531567360123521066777361495345853205284418639817028458406507362731612244134807896189948673961296574058333202474436503121380581677907438819) (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G025082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((65245542185758571304531567360123521066777361495345853205284418639817028458406507362731612244134807896189948673961296574058333202474436503121380581677907438819 : Int) * 1 + (0 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) * (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) = (65245542185758571304531567360123521066777361495345853205284418639817028458406507362731612244134807896189948673961296574058333202474436503121380581677907438819 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) + ((q11EdgeS004G025082P08LogK : Rat) * L2.lo)) = N3.frac (65245542185758571304531567360123521066777361495345853205284418639817028458406507362731612244134807896189948673961296574058333202474436503121380581677907438819) (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1281531213895953648636045694309784861856826452540707306093901932116037409624604381323322092716218836304284664604174325560876307985047944 : Int) * 8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 + (12312933222615109997995589533560844843953145068282791709381972768608484541679176511229814478585411693393902405546982698283200875817004624919241597 : Int) * 5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315) * (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) = (65245542186571224897224164619991229975992377255046760779791082892636238661134667342482437893875975651776585845725294132824434060561127760925302886922577384221 : Int) * 5481032899916967257420481170922007569424288885697177392765765965024986598269624694942616442889664013038367109643318783234630490145624315 * 8456100285336841791872805994535984181276576745029642438737828822016058054815376589964914712726705362119668994143465632843887674798128867488660345422505574400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) = N3.frac (65245542186571224897224164619991229975992377255046760779791082892636238661134667342482437893875975651776585845725294132824434060561127760925302886922577384221) (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1389130618650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((65245542186571224897224164619991229975992377255046760779791082892636238661134667342482437893875975651776585845725294132824434060561127760925302886922577384221 : Int) * 1389130618650 + (1 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) * (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) = (65245542186772106877413548432139486231563097755760077219787888516627189161897736759121638561651741106444387093063345583099933583965033903217099424184891216669 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 * 1389130618650 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) + ((q11EdgeS004G025082P08LogUp - q11EdgeS004G025082P08LogDown) / q11EdgeS004G025082P08LogDown)) = N3.frac (65245542186772106877413548432139486231563097755760077219787888516627189161897736759121638561651741106444387093063345583099933583965033903217099424184891216669) (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G025082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((65245542186772106877413548432139486231563097755760077219787888516627189161897736759121638561651741106444387093063345583099933583965033903217099424184891216669 : Int) * 1 + (0 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) * (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Int) = (65245542186772106877413548432139486231563097755760077219787888516627189161897736759121638561651741106444387093063345583099933583965033903217099424184891216669 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) + ((q11EdgeS004G025082P08LogUp - q11EdgeS004G025082P08LogDown) / q11EdgeS004G025082P08LogDown)) + ((q11EdgeS004G025082P08LogK : Rat) * L2.hi)) = N3.frac (65245542186772106877413548432139486231563097755760077219787888516627189161897736759121638561651741106444387093063345583099933583965033903217099424184891216669) (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (257079002581 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 ≤ (65245542185758571304531567360123521066777361495345853205284418639817028458406507362731612244134807896189948673961296574058333202474436503121380581677907438819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174025713970161449236061715776388650293543600650767029840778323294029572455413347988567414633233970780046616931136342486480097865441110608619880203409732665344 rfl
  have hInt114 : (65245542185758571304531567360123521066777361495345853205284418639817028458406507362731612244134807896189948673961296574058333202474436503121380581677907438819 : Int) * 1099511627776 < ((257079002581 : Int)+1) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105025595445954329895740882043298827688583431935211170637570027832500343353494079480274770886747306169902459875598023397368195402897142018505911195532951289855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) + ((q11EdgeS004G025082P08LogK : Rat) * L2.lo))) = N3.frac (257079002581) 1099511627776 := root129_rdn_cert (257079002581 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((257079002586 : Int)-1) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 < (65245542186772106877413548432139486231563097755760077219787888516627189161897736759121638561651741106444387093063345583099933583965033903217099424184891216669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172214623854046024740746664690915688319705948517473824579106908419700828984003412657720929003639704295896307892456656103916253410005462833805028839518470406143 rfl
  have hInt118 : (65245542186772106877413548432139486231563097755760077219787888516627189161897736759121638561651741106444387093063345583099933583965033903217099424184891216669 : Int) * 1099511627776 ≤ (257079002586 : Int) * 279051309416115779131802597819687477982127032585978200478348351126529915808907427468842185519981276949949076806734365883848293268338252627125791398942683955200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106836685562069754391055933128771789662421084068504375899241442706829086824904014811121256516341572654052768914277709779932039858332789793320762559424213549056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) + ((q11EdgeS004G025082P08LogUp - q11EdgeS004G025082P08LogDown) / q11EdgeS004G025082P08LogDown)) + ((q11EdgeS004G025082P08LogK : Rat) * L2.hi))) = N3.frac (257079002586) 1099511627776 := root129_rup_cert (257079002586 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G025082P08LogPositive.lo = N3.frac (257079002581) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G025082P08LogPositive.hi = N3.frac (128539501293) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (257079002581 : Int) * 1099511627776 = (257079002581 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) + ((q11EdgeS004G025082P08LogK : Rat) * L2.lo))) = q11EdgeS004G025082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (257079002586 : Int) * 549755813888 = (128539501293 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082P08LogY * q11EdgeS004G025082P08LogP6) / ((1 : Rat) - (q11EdgeS004G025082P08LogY ^ 2))))) + ((q11EdgeS004G025082P08LogUp - q11EdgeS004G025082P08LogDown) / q11EdgeS004G025082P08LogDown)) + ((q11EdgeS004G025082P08LogK : Rat) * L2.hi))) = q11EdgeS004G025082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G025082P08LogValue : QI := ⟨((257079002581 : Rat) / 1099511627776), ((128539501293 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P08LogValue_exact : logI q11EdgeS004G025082P08LogArgument = q11EdgeS004G025082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P08LogArgument q11EdgeS004G025082P08LogK q11EdgeS004G025082P08LogPositive q11EdgeS004G025082P08LogValue q11EdgeS004G025082P08LogK_exact q11EdgeS004G025082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P08LogArgument = N3.frac (44731557860790028343704334065228150515465281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (44731557860790028343704334065228150515465281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44731557860790028343704334065228150515465280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P08LogPositive.lo = N3.frac (257079002581) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G025082P08LogPositive.hi = N3.frac (128539501293) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G025082P08LogValue.lo = N3.frac (257079002581) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G025082P08LogValue.hi = N3.frac (128539501293) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (257079002581 : Int) * 1099511627776 = (257079002581 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G025082P08LogPositive.lo = q11EdgeS004G025082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128539501293 : Int) * 549755813888 = (128539501293 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G025082P08LogPositive.hi = q11EdgeS004G025082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P08AtanMagnitude : Rat := ((4451456687428755080159 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082P08AtanReduced : Rat := ((4451456687428755080159 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082P08AtanRatio : Rat := ((2831020541065020320636 : Rat) / 33320778340486265240477)
def q11EdgeS004G025082P08AtanDown : Rat := ((93417385739 : Rat) / 1099511627776)
def q11EdgeS004G025082P08AtanUp : Rat := ((23354346435 : Rat) / 274877906944)
def q11EdgeS004G025082P08AtanIndex : Nat := 3
theorem q11EdgeS004G025082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P08AtanArgument = q11EdgeS004G025082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P08AtanArgument = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (4451456687428755080159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4451456687428755080159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P08AtanMagnitude = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4451456687428755080159 : Int) * 4991602069550000000000 = (4451456687428755080159 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P08AtanArgument = q11EdgeS004G025082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P08AtanMagnitude = q11EdgeS004G025082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P08AtanMagnitude = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (4451456687428755080159 : Int) * 1 ≤ (1 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540145382121244919841 rfl
  have hBridge6 : q11EdgeS004G025082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P08AtanReduced = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4451456687428755080159 : Int) * 4991602069550000000000 = (4451456687428755080159 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P08AtanMagnitude = q11EdgeS004G025082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P08AtanIndex_exact : atIdx q11EdgeS004G025082P08AtanReduced = q11EdgeS004G025082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P08AtanReduced = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt12 : (1 : Int) * 4991602069550000000000 ≤ (4451456687428755080159 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30620051429880040641272 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt24 : (3 : Int) * 4991602069550000000000 ≤ (4451456687428755080159 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20636847290780040641272 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt36 : (5 : Int) * 4991602069550000000000 ≤ (4451456687428755080159 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10653643151680040641272 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G025082P08AtanIndex]
theorem q11EdgeS004G025082P08AtanRatio_exact : (q11EdgeS004G025082P08AtanReduced - (q11EdgeS004G025082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P08AtanReduced * ((q11EdgeS004G025082P08AtanIndex : Rat) / 4)) = q11EdgeS004G025082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P08AtanReduced = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G025082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G025082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4451456687428755080159 : Int) * 4 - (3 : Int) * 4991602069550000000000) * (4991602069550000000000 : Int) = (707755135266255080159 : Int) * 4991602069550000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082P08AtanReduced - ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (707755135266255080159) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19966408278200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4451456687428755080159 : Int) * (3 : Int) * (19966408278200000000000 : Int) = (13354370062286265240477 : Int) * 4991602069550000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082P08AtanReduced * ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (13354370062286265240477) (19966408278200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19966408278200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19966408278200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19966408278200000000000 + (13354370062286265240477 : Int) * 1) * (19966408278200000000000 : Int) = (33320778340486265240477 : Int) * 1 * 19966408278200000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P08AtanReduced * ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33320778340486265240477) (19966408278200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19966408278200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33320778340486265240477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33320778340486265240477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (707755135266255080159 : Int) * 19966408278200000000000 * (33320778340486265240477 : Int) = (2831020541065020320636 : Int) * 4991602069550000000000 * (33320778340486265240477 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P08AtanReduced - ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P08AtanReduced * ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2831020541065020320636) (33320778340486265240477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P08AtanRatio = N3.frac (2831020541065020320636) (33320778340486265240477) := rfl
  have hInt35 : (33320778340486265240477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (33320778340486265240477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2831020541065020320636 : Int) * 33320778340486265240477 = (2831020541065020320636 : Int) * 33320778340486265240477 := rfl
  have hBridge38 : ((q11EdgeS004G025082P08AtanReduced - ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P08AtanReduced * ((q11EdgeS004G025082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P08AtanDown_exact : rdn q11EdgeS004G025082P08AtanRatio = q11EdgeS004G025082P08AtanDown := by
  have hBridge1 : q11EdgeS004G025082P08AtanRatio = N3.frac (2831020541065020320636) (33320778340486265240477) := rfl
  have hInt2 : 0 < (33320778340486265240477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93417385739 : Int) * 33320778340486265240477 ≤ (2831020541065020320636 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16771024595898298228033 rfl
  have hInt4 : (2831020541065020320636 : Int) * 1099511627776 < ((93417385739 : Int)+1) * 33320778340486265240477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16549753744587967012443 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P08AtanRatio) = N3.frac (93417385739) 1099511627776 := root129_rdn_cert (93417385739 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93417385739 : Int) * 1099511627776 = (93417385739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P08AtanRatio) = q11EdgeS004G025082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P08AtanUp_exact : rup q11EdgeS004G025082P08AtanRatio = q11EdgeS004G025082P08AtanUp := by
  have hBridge1 : q11EdgeS004G025082P08AtanRatio = N3.frac (2831020541065020320636) (33320778340486265240477) := rfl
  have hInt2 : 0 < (33320778340486265240477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93417385740 : Int)-1) * 33320778340486265240477 < (2831020541065020320636 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16771024595898298228032 rfl
  have hInt4 : (2831020541065020320636 : Int) * 1099511627776 ≤ (93417385740 : Int) * 33320778340486265240477 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16549753744587967012444 rfl
  have hBridge5 : (rup q11EdgeS004G025082P08AtanRatio) = N3.frac (93417385740) 1099511627776 := root129_rup_cert (93417385740 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P08AtanUp = N3.frac (23354346435) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93417385740 : Int) * 274877906944 = (23354346435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P08AtanRatio) = q11EdgeS004G025082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P08AtanH0 : Rat := ((8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G025082P08AtanH1 : Rat := ((2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G025082P08AtanH2 : Rat := ((1218146902025745782079043612162559970507006159864833673411441367020373879693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G025082P08AtanH3 : Rat := ((143881105111220674157455141959409397437588216979215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G025082P08AtanH4 : Rat := ((13219642744136138836582847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G025082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P08AtanP1 : Rat := ((8726807958309120576121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G025082P08AtanP2 : Rat := ((76157177141207401571444130672417378955406641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G025082P08AtanP3 : Rat := ((664609059558246192235819428847758084180966069111317160033749419561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G025082P08AtanP4 : Rat := ((5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G025082P08AtanP5 : Rat := ((50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G025082P08AtanP6 : Rat := ((441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G025082P08AtanH6_exact : hsum (-q11EdgeS004G025082P08AtanDown ^ 2) 6 0 = q11EdgeS004G025082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge8 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (-8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P08AtanH5_exact : hsum (-q11EdgeS004G025082P08AtanDown ^ 2) 5 1 = q11EdgeS004G025082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge8 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (-8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8726807958309120576121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH6)) = q11EdgeS004G025082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P08AtanDown ^ 2) 5 0 q11EdgeS004G025082P08AtanH6 q11EdgeS004G025082P08AtanH5 q11EdgeS004G025082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a56553f4c18a951a : q11EdgeS004G025082P08AtanH4 = N3.frac (13219642744136138836582847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanH4_exact : hsum (-q11EdgeS004G025082P08AtanDown ^ 2) 4 2 = q11EdgeS004G025082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge8 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (-8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P08AtanH4 = N3.frac (13219642744136138836582847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a56553f4c18a951a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8726807958309120576121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8726807958309120576121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH5) = N3.frac (-8726807958309120576121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8726807958309120576121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219642744136138836582847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH5)) = N3.frac (13219642744136138836582847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219642744136138836582847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219642744136138836582847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH5)) = q11EdgeS004G025082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P08AtanDown ^ 2) 4 1 q11EdgeS004G025082P08AtanH5 q11EdgeS004G025082P08AtanH4 q11EdgeS004G025082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23466d93a7d57bfb : q11EdgeS004G025082P08AtanH3 = N3.frac (143881105111220674157455141959409397437588216979215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanH3_exact : hsum (-q11EdgeS004G025082P08AtanDown ^ 2) 3 3 = q11EdgeS004G025082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge8 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (-8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P08AtanH3 = N3.frac (143881105111220674157455141959409397437588216979215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23466d93a7d57bfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P08AtanH4 = N3.frac (13219642744136138836582847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a56553f4c18a951a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8726807958309120576121 : Int) * (13219642744136138836582847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115365283505530677815665211357517358335586396487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH4) = N3.frac (-115365283505530677815665211357517358335586396487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115365283505530677815665211357517358335586396487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143881105111220674157455141959409397437588216979215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH4)) = N3.frac (143881105111220674157455141959409397437588216979215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143881105111220674157455141959409397437588216979215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143881105111220674157455141959409397437588216979215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH4)) = q11EdgeS004G025082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P08AtanDown ^ 2) 3 2 q11EdgeS004G025082P08AtanH4 q11EdgeS004G025082P08AtanH3 q11EdgeS004G025082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_794a6eeb861fb9b0 : q11EdgeS004G025082P08AtanH2 = N3.frac (1218146902025745782079043612162559970507006159864833673411441367020373879693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanH2_exact : hsum (-q11EdgeS004G025082P08AtanDown ^ 2) 2 4 = q11EdgeS004G025082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge8 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (-8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P08AtanH2 = N3.frac (1218146902025745782079043612162559970507006159864833673411441367020373879693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_794a6eeb861fb9b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P08AtanH3 = N3.frac (143881105111220674157455141959409397437588216979215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23466d93a7d57bfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8726807958309120576121 : Int) * (143881105111220674157455141959409397437588216979215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1255622773134911664436311170456512192288036133994052913366346095082325015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH3) = N3.frac (-1255622773134911664436311170456512192288036133994052913366346095082325015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1255622773134911664436311170456512192288036133994052913366346095082325015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218146902025745782079043612162559970507006159864833673411441367020373879693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH3)) = N3.frac (1218146902025745782079043612162559970507006159864833673411441367020373879693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218146902025745782079043612162559970507006159864833673411441367020373879693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218146902025745782079043612162559970507006159864833673411441367020373879693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH3)) = q11EdgeS004G025082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P08AtanDown ^ 2) 2 3 q11EdgeS004G025082P08AtanH3 q11EdgeS004G025082P08AtanH2 q11EdgeS004G025082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c302d3cbb3fa9a8b : q11EdgeS004G025082P08AtanH1 = N3.frac (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanH1_exact : hsum (-q11EdgeS004G025082P08AtanDown ^ 2) 1 5 = q11EdgeS004G025082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge8 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (-8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P08AtanH1 = N3.frac (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c302d3cbb3fa9a8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P08AtanH2 = N3.frac (1218146902025745782079043612162559970507006159864833673411441367020373879693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_794a6eeb861fb9b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8726807958309120576121 : Int) * (1218146902025745782079043612162559970507006159864833673411441367020373879693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10630534078987878884086541457780253618825162071452789218077652742576583036286556779729520102610853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH2) = N3.frac (-10630534078987878884086541457780253618825162071452789218077652742576583036286556779729520102610853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10630534078987878884086541457780253618825162071452789218077652742576583036286556779729520102610853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH2)) = N3.frac (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH2)) = q11EdgeS004G025082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P08AtanDown ^ 2) 1 4 q11EdgeS004G025082P08AtanH2 q11EdgeS004G025082P08AtanH1 q11EdgeS004G025082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69a663a2dc77dd96 : q11EdgeS004G025082P08AtanH0 = N3.frac (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanH0_exact : hsum (-q11EdgeS004G025082P08AtanDown ^ 2) 0 6 = q11EdgeS004G025082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge8 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (-8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P08AtanH0 = N3.frac (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69a663a2dc77dd96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P08AtanH1 = N3.frac (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c302d3cbb3fa9a8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8726807958309120576121 : Int) * (2456434492409663266282163529168052438747298561250481160070755404292087200240353278496791690309134427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21436832077425674433788629070221878165703995593015753413820683247637222267185898775017059895579525205793855112663075217667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH1) = N3.frac (-21436832077425674433788629070221878165703995593015753413820683247637222267185898775017059895579525205793855112663075217667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21436832077425674433788629070221878165703995593015753413820683247637222267185898775017059895579525205793855112663075217667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH1)) = N3.frac (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P08AtanDown ^ 2)) * q11EdgeS004G025082P08AtanH1)) = q11EdgeS004G025082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P08AtanDown ^ 2) 0 5 q11EdgeS004G025082P08AtanH1 q11EdgeS004G025082P08AtanH0 q11EdgeS004G025082P08AtanH1_exact hBridge33
theorem q11EdgeS004G025082P08AtanP0_exact : (q11EdgeS004G025082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4fabb44dad99a120 : q11EdgeS004G025082P08AtanP1 = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanP1_exact : (q11EdgeS004G025082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P08AtanP1 = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fabb44dad99a120
  have hBridge2 : q11EdgeS004G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge10 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8726807958309120576121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08AtanP0 * (q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8726807958309120576121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8726807958309120576121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P08AtanP0 * (q11EdgeS004G025082P08AtanDown ^ 2)) = q11EdgeS004G025082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08AtanDown ^ 2) 0 q11EdgeS004G025082P08AtanP0 q11EdgeS004G025082P08AtanP1 q11EdgeS004G025082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e593e7741d8c7574 : q11EdgeS004G025082P08AtanP2 = N3.frac (76157177141207401571444130672417378955406641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanP2_exact : (q11EdgeS004G025082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P08AtanP2 = N3.frac (76157177141207401571444130672417378955406641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e593e7741d8c7574
  have hBridge2 : q11EdgeS004G025082P08AtanP1 = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fabb44dad99a120
  have hBridge3 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge10 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8726807958309120576121 : Int) * (8726807958309120576121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76157177141207401571444130672417378955406641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08AtanP1 * (q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (76157177141207401571444130672417378955406641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76157177141207401571444130672417378955406641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76157177141207401571444130672417378955406641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P08AtanP1 * (q11EdgeS004G025082P08AtanDown ^ 2)) = q11EdgeS004G025082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08AtanDown ^ 2) 1 q11EdgeS004G025082P08AtanP1 q11EdgeS004G025082P08AtanP2 q11EdgeS004G025082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_311e2518a112d438 : q11EdgeS004G025082P08AtanP3 = N3.frac (664609059558246192235819428847758084180966069111317160033749419561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanP3_exact : (q11EdgeS004G025082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P08AtanP3 = N3.frac (664609059558246192235819428847758084180966069111317160033749419561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_311e2518a112d438
  have hBridge2 : q11EdgeS004G025082P08AtanP2 = N3.frac (76157177141207401571444130672417378955406641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e593e7741d8c7574
  have hBridge3 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge10 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76157177141207401571444130672417378955406641 : Int) * (8726807958309120576121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (664609059558246192235819428847758084180966069111317160033749419561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08AtanP2 * (q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (664609059558246192235819428847758084180966069111317160033749419561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664609059558246192235819428847758084180966069111317160033749419561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (664609059558246192235819428847758084180966069111317160033749419561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P08AtanP2 * (q11EdgeS004G025082P08AtanDown ^ 2)) = q11EdgeS004G025082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08AtanDown ^ 2) 2 q11EdgeS004G025082P08AtanP2 q11EdgeS004G025082P08AtanP3 q11EdgeS004G025082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70e297cb9c0075df : q11EdgeS004G025082P08AtanP4 = N3.frac (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanP4_exact : (q11EdgeS004G025082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P08AtanP4 = N3.frac (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70e297cb9c0075df
  have hBridge2 : q11EdgeS004G025082P08AtanP3 = N3.frac (664609059558246192235819428847758084180966069111317160033749419561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_311e2518a112d438
  have hBridge3 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge10 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664609059558246192235819428847758084180966069111317160033749419561 : Int) * (8726807958309120576121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08AtanP3 * (q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P08AtanP3 * (q11EdgeS004G025082P08AtanDown ^ 2)) = q11EdgeS004G025082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08AtanDown ^ 2) 3 q11EdgeS004G025082P08AtanP3 q11EdgeS004G025082P08AtanP4 q11EdgeS004G025082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c95906db81cfb793 : q11EdgeS004G025082P08AtanP5 = N3.frac (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanP5_exact : (q11EdgeS004G025082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P08AtanP5 = N3.frac (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c95906db81cfb793
  have hBridge2 : q11EdgeS004G025082P08AtanP4 = N3.frac (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70e297cb9c0075df
  have hBridge3 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge10 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5799915630117243170312627869019921038427232750229876027750527046193601842816445666902881 : Int) * (8726807958309120576121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08AtanP4 * (q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P08AtanP4 * (q11EdgeS004G025082P08AtanDown ^ 2)) = q11EdgeS004G025082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08AtanDown ^ 2) 4 q11EdgeS004G025082P08AtanP4 q11EdgeS004G025082P08AtanP5 q11EdgeS004G025082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b916e386e0d6c37b : q11EdgeS004G025082P08AtanP6 = N3.frac (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanP6_exact : (q11EdgeS004G025082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P08AtanP6 = N3.frac (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b916e386e0d6c37b
  have hBridge2 : q11EdgeS004G025082P08AtanP5 = N3.frac (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c95906db81cfb793
  have hBridge3 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93417385739 : Int) * (93417385739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726807958309120576121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P08AtanDown ^ 2) = (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanDown) := pow_two q11EdgeS004G025082P08AtanDown
  have hBridge10 : (q11EdgeS004G025082P08AtanDown ^ 2) = N3.frac (8726807958309120576121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50614749878428615432740425182838920629231317087648863215813546838301208074754781760958186093733510636474704601 : Int) * (8726807958309120576121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P08AtanP5 * (q11EdgeS004G025082P08AtanDown ^ 2)) = N3.frac (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P08AtanP5 * (q11EdgeS004G025082P08AtanDown ^ 2)) = q11EdgeS004G025082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P08AtanDown ^ 2) 5 q11EdgeS004G025082P08AtanP5 q11EdgeS004G025082P08AtanP6 q11EdgeS004G025082P08AtanP5_exact hBridge19
def q11EdgeS004G025082P08AtanSeries : QI := ⟨((13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101 : Rat) / (45045 * 2 ^ 520)), ((13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G025082P08AtanShifted : QI := ⟨((10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082P08AtanPositive : QI := ⟨((10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082P08AtanValue : QI := ⟨((800730523569 : Rat) / 1099511627776), ((800730523571 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7f9a9ebb3415ac57 : q11EdgeS004G025082P08AtanSeries.lo = N3.frac (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67d106f9f7fec7d5 : q11EdgeS004G025082P08AtanSeries.hi = N3.frac (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanSeries_exact : atser q11EdgeS004G025082P08AtanRatio = q11EdgeS004G025082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P08AtanRatio q11EdgeS004G025082P08AtanDown q11EdgeS004G025082P08AtanUp q11EdgeS004G025082P08AtanH0 q11EdgeS004G025082P08AtanP6 q11EdgeS004G025082P08AtanSeries
    q11EdgeS004G025082P08AtanDown_exact q11EdgeS004G025082P08AtanUp_exact q11EdgeS004G025082P08AtanH0_exact q11EdgeS004G025082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P08AtanDown = N3.frac (93417385739) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P08AtanUp = N3.frac (23354346435) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G025082P08AtanH0 = N3.frac (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69a663a2dc77dd96
  have hBridge7 : q11EdgeS004G025082P08AtanP6 = N3.frac (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b916e386e0d6c37b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (93417385739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93417385739 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (93417385739 : Int) * (8926058995493712588723971301920214266386726576560243718544413987165706788021168840616704089220098060719610635772906989330173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (833849096311107011650027488907446687524579738352051203227115269042765826329144234081538056549492572209649710683884684627625928372602847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanH0) = N3.frac (833849096311107011650027488907446687524579738352051203227115269042765826329144234081538056549492572209649710683884684627625928372602847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (93417385739 : Int) * (441705202046896434336000924546643369537671889290565259592924780443315730184155975839081647481785551943951130493496956840704409432721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41262945242537856574149882703034417349767416973873637908744924329885108990779744301101454454321578882425104065076130648210718592454687825365819 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanP6) = N3.frac (41262945242537856574149882703034417349767416973873637908744924329885108990779744301101454454321578882425104065076130648210718592454687825365819) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (41262945242537856574149882703034417349767416973873637908744924329885108990779744301101454454321578882425104065076130648210718592454687825365819 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (41262945242537856574149882703034417349767416973873637908744924329885108990779744301101454454321578882425104065076130648210718592454687825365819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanP6) / (13 : Rat)) = N3.frac (41262945242537856574149882703034417349767416973873637908744924329885108990779744301101454454321578882425104065076130648210718592454687825365819) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((833849096311107011650027488907446687524579738352051203227115269042765826329144234081538056549492572209649710683884684627625928372602847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (41262945242537856574149882703034417349767416973873637908744924329885108990779744301101454454321578882425104065076130648210718592454687825365819 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanH0) - ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanP6) / (13 : Rat))) = N3.frac (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((833849096311107011650027488907446687524579738352051203227115269042765826329144234081538056549492572209649710683884684627625928372602847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (41262945242537856574149882703034417349767416973873637908744924329885108990779744301101454454321578882425104065076130648210718592454687825365819 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13104802128506840737866164495296900663596754487007543766353994133633376430385550665400113900757636260061734303939204756366763467983796340612657320282739251642771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanH0) + ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanP6) / (13 : Rat))) = N3.frac (13104802128506840737866164495296900663596754487007543766353994133633376430385550665400113900757636260061734303939204756366763467983796340612657320282739251642771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23354346435 : Int) * 1099511627776 - (93417385739 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G025082P08AtanUp - q11EdgeS004G025082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13104802128506840737866164495296900663596754487007543766353994133633376430385550665400113900757636260061734303939204756366763467983796340612657320282739251642771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanH0) + ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P08AtanUp - q11EdgeS004G025082P08AtanDown)) = N3.frac (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082P08AtanSeries.lo = N3.frac (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9a9ebb3415ac57
  have hBridge52 : q11EdgeS004G025082P08AtanSeries.hi = N3.frac (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67d106f9f7fec7d5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanH0) - ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanP6) / (13 : Rat))) = q11EdgeS004G025082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanH0) + ((q11EdgeS004G025082P08AtanDown * q11EdgeS004G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P08AtanUp - q11EdgeS004G025082P08AtanDown)) = q11EdgeS004G025082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34e1722e2ab37cf0 : q11EdgeS004G025082P08AtanShifted.lo = N3.frac (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e76fca34fabce38e : q11EdgeS004G025082P08AtanShifted.hi = N3.frac (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanShifted_exact : atanS q11EdgeS004G025082P08AtanReduced = q11EdgeS004G025082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P08AtanReduced q11EdgeS004G025082P08AtanRatio q11EdgeS004G025082P08AtanIndex q11EdgeS004G025082P08AtanSeries q11EdgeS004G025082P08AtanShifted
    q11EdgeS004G025082P08AtanIndex_exact q11EdgeS004G025082P08AtanRatio_exact q11EdgeS004G025082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P08AtanSeries.lo = N3.frac (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9a9ebb3415ac57
  have hBridge9 : q11EdgeS004G025082P08AtanSeries.hi = N3.frac (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67d106f9f7fec7d5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13104802128506554785655633707950841804909622458495309878154365189322668828059944561594807797129629626982365855397549550395592490398404240332811609296109466517101 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G025082P08AtanSeries.lo) = N3.frac (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13104802128647459901315148365359484710812787663249989369690337759123827155631875535375250243115955448474229299780099160479127229312121794677130861094361092620691 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G025082P08AtanSeries.hi) = N3.frac (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P08AtanShifted.lo = N3.frac (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34e1722e2ab37cf0
  have hBridge21 : q11EdgeS004G025082P08AtanShifted.hi = N3.frac (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e76fca34fabce38e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G025082P08AtanSeries.lo) = q11EdgeS004G025082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G025082P08AtanSeries.hi) = q11EdgeS004G025082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cc86cd00e53eab87 : q11EdgeS004G025082P08AtanPositive.lo = N3.frac (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e89dae4fe55a4c65 : q11EdgeS004G025082P08AtanPositive.hi = N3.frac (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P08AtanPositive_exact : atanP q11EdgeS004G025082P08AtanMagnitude = q11EdgeS004G025082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P08AtanMagnitude q11EdgeS004G025082P08AtanReduced q11EdgeS004G025082P08AtanShifted q11EdgeS004G025082P08AtanPositive
    q11EdgeS004G025082P08AtanReduced_exact q11EdgeS004G025082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P08AtanMagnitude = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hInt5 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (4451456687428755080159 : Int) * 1 ≤ (1 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540145382121244919841 rfl
  have hBridge8 : q11EdgeS004G025082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P08AtanShifted.lo = N3.frac (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34e1722e2ab37cf0
  have hBridge10 : q11EdgeS004G025082P08AtanShifted.hi = N3.frac (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e76fca34fabce38e
  have hBridge11 : q11EdgeS004G025082P08AtanPositive.lo = N3.frac (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc86cd00e53eab87
  have hBridge12 : q11EdgeS004G025082P08AtanPositive.hi = N3.frac (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e89dae4fe55a4c65
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G025082P08AtanShifted.lo = q11EdgeS004G025082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G025082P08AtanShifted.hi = q11EdgeS004G025082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G025082P08AtanValue_exact : atanI q11EdgeS004G025082P08AtanArgument = q11EdgeS004G025082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P08AtanArgument q11EdgeS004G025082P08AtanMagnitude q11EdgeS004G025082P08AtanPositive q11EdgeS004G025082P08AtanValue
    q11EdgeS004G025082P08AtanMagnitude_exact q11EdgeS004G025082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P08AtanArgument = N3.frac (4451456687428755080159) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (4451456687428755080159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4451456687428755080159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P08AtanPositive.lo = N3.frac (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc86cd00e53eab87
  have hBridge10 : q11EdgeS004G025082P08AtanPositive.hi = N3.frac (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e89dae4fe55a4c65
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (800730523569 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10619350615829187685230191049663503817126059851681745528382402061318716647255625761653250825180593896133010261747599021296133667396667948871805778339216504951779390051355459584 rfl
  have hInt13 : (10738187443965999232830150683367113437307084973524226500651322818336257760828826533191333432053539120772111448499324961984554989040057719664407001245263476906985922826562982109 : Int) * 1099511627776 < ((800730523569 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4125637377438983368244221939696416564033804244719239815845083906270318038649230770818439305701441379753158806904995318564885464714272804136912574187127687048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P08AtanPositive.lo) = N3.frac (800730523569) 1099511627776 := root129_rdn_cert (800730523569 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((800730523571 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10649334894552426522464154915431375776347680233585998054849642321978074019094908959145092843445473942378456280215711914113100259366610880781016393491982182257545094519718936575 rfl
  have hInt17 : (10738187443979436991830368794663665576895330848453844398664621179766295824226712597438459900934612073989216722117007153861730405517931729938288945117045326216321507328991670051 : Int) * 1099511627776 ≤ (800730523571 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4095653098715744531010258073928544604812183862814987289377843645610960666809947573326597287436561333507712788436882425747918872744329872227701959034362009742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G025082P08AtanPositive.hi) = N3.frac (800730523571) 1099511627776 := root129_rup_cert (800730523571 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P08AtanValue.lo = N3.frac (800730523569) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G025082P08AtanValue.hi = N3.frac (800730523571) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800730523569 : Int) * 1099511627776 = (800730523569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P08AtanPositive.lo) = q11EdgeS004G025082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (800730523571 : Int) * 1099511627776 = (800730523571 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P08AtanPositive.hi) = q11EdgeS004G025082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P08 : EV := ⟨⟨((-27336002669 : Rat) / 549755813888), ((-27336002667 : Rat) / 549755813888)⟩, ⟨((257079002581 : Rat) / 2199023255552), ((128539501293 : Rat) / 1099511627776)⟩, ⟨((800730523569 : Rat) / 1099511627776), ((800730523571 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G025082P08AtU_exact : edge q11EdgeS004G025082P08U q11EdgeS004G025082Y = q11EdgeS004G025082P08 := by
  refine q11Edge082_exact q11EdgeS004G025082P08U q11EdgeS004G025082Y q11EdgeS004G025082P08LogArgument q11EdgeS004G025082P08AtanArgument q11EdgeS004G025082P08LogValue q11EdgeS004G025082P08AtanValue q11EdgeS004G025082P08
    q11EdgeS004G025082P08LogArgument_exact q11EdgeS004G025082P08AtanArgument_exact q11EdgeS004G025082P08LogValue_exact q11EdgeS004G025082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P08U = N3.frac (4451456687428755080159) (5950252330075164205000) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (5950252330075164205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950252330075164204999 rfl
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (4451456687428755080159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4451456687428755080159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P08LogValue.lo = N3.frac (257079002581) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G025082P08LogValue.hi = N3.frac (128539501293) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (257079002581 : Int) * (2199023255552 : Int) = (257079002581 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.lo) = N3.frac (257079002581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (128539501293 : Int) * (1099511627776 : Int) = (128539501293 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.hi) = N3.frac (128539501293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P08AtanValue.lo = N3.frac (800730523569) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G025082P08AtanValue.hi = N3.frac (800730523571) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((257079002581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1941944252971 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1941944252971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4451456687428755080159 : Int) * (-1941944252971 : Int) * (13084743250237761270940077916160000 : Int) = (-8644480731501596030923890478902389 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.lo) - (1 : Rat))) = N3.frac (-8644480731501596030923890478902389) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (800730523569 : Int) * (10222455664248250992921935872 : Int) = (6245200216560742894099921875 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.lo) = N3.frac (6245200216560742894099921875) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8644480731501596030923890478902389 : Int) * 10222455664248250992921935872 + (6245200216560742894099921875 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (-650624454303845126475990478902389 : Int) * 13084743250237761270940077916160000 * 10222455664248250992921935872 := rfl
  have hBridge57 : ((q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.lo)) = N3.frac (-650624454303845126475990478902389) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((128539501293 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-970972126483 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.hi) - (1 : Rat)) = N3.frac (-970972126483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4451456687428755080159 : Int) * (-970972126483 : Int) * (6542371625118880635470038958080000 : Int) = (-4322240365739669373743373351750797 : Int) * 5950252330075164205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.hi) - (1 : Rat))) = N3.frac (-4322240365739669373743373351750797) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (800730523571 : Int) * (10222455664248250992921935872 : Int) = (6245200216576341650567265625 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.hi) = N3.frac (6245200216576341650567265625) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4322240365739669373743373351750797 : Int) * 10222455664248250992921935872 + (6245200216576341650567265625 : Int) * 6542371625118880635470038958080000) * (6542371625118880635470038958080000 : Int) = (-325312227130810717380323351750797 : Int) * 6542371625118880635470038958080000 * 10222455664248250992921935872 := rfl
  have hBridge77 : ((q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.hi)) = N3.frac (-325312227130810717380323351750797) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-54672005338 : Int) * 13084743250237761270940077916160000 ≤ (-650624454303845126475990478902389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 865870066584718070591921256923136 rfl
  have hInt80 : (-650624454303845126475990478902389 : Int) * 1099511627776 < ((-54672005338 : Int)+1) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12218873183653043200348156659236863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.lo))) = N3.frac (-54672005338) 1099511627776 := root129_rdn_cert (-54672005338 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6542371625118880635470038958080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-54672005334 : Int)-1) * 6542371625118880635470038958080000 < (-325312227130810717380323351750797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4018540162260537192064572381462527 rfl
  have hInt84 : (-325312227130810717380323351750797 : Int) * 1099511627776 ≤ (-54672005334 : Int) * 6542371625118880635470038958080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2523831462858343443405466576617472 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.hi))) = N3.frac (-54672005334) 1099511627776 := root129_rup_cert (-54672005334 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P08.g.lo = N3.frac (-27336002669) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-54672005338 : Int) * 549755813888 = (-27336002669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.lo))) = q11EdgeS004G025082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P08.g.hi = N3.frac (-27336002667) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-54672005334 : Int) * 549755813888 = (-27336002667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P08AtanValue.hi))) = q11EdgeS004G025082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P08.l.lo = N3.frac (257079002581) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (257079002581 : Int) * 2199023255552 = (257079002581 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.lo) = q11EdgeS004G025082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P08.l.hi = N3.frac (128539501293) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (128539501293 : Int) * 1099511627776 = (128539501293 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P08LogValue.hi) = q11EdgeS004G025082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P08.a.lo = N3.frac (800730523569) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (800730523569 : Int) * 1099511627776 = (800730523569 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G025082P08AtanValue.lo = q11EdgeS004G025082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P08.a.hi = N3.frac (800730523571) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (800730523571 : Int) * 1099511627776 = (800730523571 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G025082P08AtanValue.hi = q11EdgeS004G025082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P08_exact : edge (q11EdgeS004G025082X - pinnedEdge 8) q11EdgeS004G025082Y = q11EdgeS004G025082P08 := by
  rw [q11EdgeS004G025082P08U_exact]
  exact q11EdgeS004G025082P08AtU_exact

end Li2Lean.P0.Q11Data
end
