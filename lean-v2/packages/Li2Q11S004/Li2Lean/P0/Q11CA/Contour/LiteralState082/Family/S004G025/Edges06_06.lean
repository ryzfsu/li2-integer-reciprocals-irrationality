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
def q11EdgeS004G025082P06U : Rat := ((5939019769947546131409 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082P06LogArgument : Rat := ((60188047048563646812055389320190161896325281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082P06AtanArgument : Rat := ((5939019769947546131409 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082P06U_exact : q11EdgeS004G025082X - pinnedEdge 6 = q11EdgeS004G025082P06U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (32 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (5939019769947546131409 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 6) = N3.frac (5939019769947546131409) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P06U = N3.frac (5939019769947546131409) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5939019769947546131409 : Int) * 5950252330075164205000 = (5939019769947546131409 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 6) = q11EdgeS004G025082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P06LogArgument_exact : q11EdgeS004G025082P06U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P06LogArgument := by
  have hBridge1 : q11EdgeS004G025082P06U = N3.frac (5939019769947546131409) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5939019769947546131409 : Int) * (5939019769947546131409 : Int) * (35405502791564920871873344957713282025000000 : Int) = (35271955827827803774852889320190161896325281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082P06U * q11EdgeS004G025082P06U) = N3.frac (35271955827827803774852889320190161896325281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06U ^ 2) = (q11EdgeS004G025082P06U * q11EdgeS004G025082P06U) := pow_two q11EdgeS004G025082P06U
  have hBridge8 : (q11EdgeS004G025082P06U ^ 2) = N3.frac (35271955827827803774852889320190161896325281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35271955827827803774852889320190161896325281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (60188047048563646812055389320190161896325281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P06U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (60188047048563646812055389320190161896325281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P06LogArgument = N3.frac (60188047048563646812055389320190161896325281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60188047048563646812055389320190161896325281 : Int) * 35405502791564920871873344957713282025000000 = (60188047048563646812055389320190161896325281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082P06U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P06AtanArgument_exact : q11EdgeS004G025082P06U / q11EdgeS004G025082Y = q11EdgeS004G025082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P06U = N3.frac (5939019769947546131409) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5939019769947546131409 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (5939019769947546131409 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P06U / q11EdgeS004G025082Y) = N3.frac (5939019769947546131409) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P06AtanArgument = N3.frac (5939019769947546131409) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5939019769947546131409 : Int) * 4991602069550000000000 = (5939019769947546131409 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P06U / q11EdgeS004G025082Y) = q11EdgeS004G025082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P06LogK : Int := 1
def q11EdgeS004G025082P06LogDown : Rat := ((467282289229 : Rat) / 549755813888)
def q11EdgeS004G025082P06LogUp : Rat := ((934564578459 : Rat) / 1099511627776)
def q11EdgeS004G025082P06LogY : Rat := ((-82473524659 : Rat) / 1017038103117)
theorem q11EdgeS004G025082P06LogK_exact : logRed q11EdgeS004G025082P06LogArgument = q11EdgeS004G025082P06LogK := by
  have hBridge1 : q11EdgeS004G025082P06LogArgument = N3.frac (60188047048563646812055389320190161896325281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17292081542018298815698557456757149427561121 : Int) * 60188047048563646812055389320190161896325281 + (-29395899940914075274063098478104108920903917 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P06LogArgument.num = (60188047048563646812055389320190161896325281 : Int) ∧ q11EdgeS004G025082P06LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (17292081542018298815698557456757149427561121) (-29395899940914075274063098478104108920903917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 60188047048563646812055389320190161896325281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60188047048563646812055389320190161896325281 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60188047048563646812055389320190161896325281 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (60188047048563646812055389320190161896325281 : Int) * 1 * (70811005583129841743746689915426564050000000 : Int) = (60188047048563646812055389320190161896325281 : Int) * 35405502791564920871873344957713282025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P06LogArgument / pow2z (1 : Int)) = N3.frac (60188047048563646812055389320190161896325281) (70811005583129841743746689915426564050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (60188047048563646812055389320190161896325281 : Int) * 3 ≤ (4 : Int) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102679881186828426538820591701135770511024157 rfl
  have hBridge42 : (q11EdgeS004G025082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (70811005583129841743746689915426564050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70811005583129841743746689915426564049999999 rfl
  have hInt45 : (2 : Int) * 70811005583129841743746689915426564050000000 ≤ (60188047048563646812055389320190161896325281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38942129979431256948672788129717357588975843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60188047048563646812055389320190161896325281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G025082P06LogDown_exact : rdn (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK) = q11EdgeS004G025082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogArgument = N3.frac (60188047048563646812055389320190161896325281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70811005583129841743746689915426564050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60188047048563646812055389320190161896325281 : Int) * 1 * (70811005583129841743746689915426564050000000 : Int) = (60188047048563646812055389320190161896325281 : Int) * 35405502791564920871873344957713282025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK) = N3.frac (60188047048563646812055389320190161896325281) (70811005583129841743746689915426564050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70811005583129841743746689915426564050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (934564578458 : Int) * 70811005583129841743746689915426564050000000 ≤ (60188047048563646812055389320190161896325281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39862803536897333372224465845993430190605056 rfl
  have hInt18 : (60188047048563646812055389320190161896325281 : Int) * 1099511627776 < ((934564578458 : Int)+1) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30948202046232508371522224069433133859394943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK)) = N3.frac (934564578458) 1099511627776 := root129_rdn_cert (934564578458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P06LogDown = N3.frac (467282289229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (934564578458 : Int) * 549755813888 = (467282289229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK)) = q11EdgeS004G025082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P06LogUp_exact : rup (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK) = q11EdgeS004G025082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogArgument = N3.frac (60188047048563646812055389320190161896325281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70811005583129841743746689915426564050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60188047048563646812055389320190161896325281 : Int) * 1 * (70811005583129841743746689915426564050000000 : Int) = (60188047048563646812055389320190161896325281 : Int) * 35405502791564920871873344957713282025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK) = N3.frac (60188047048563646812055389320190161896325281) (70811005583129841743746689915426564050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (70811005583129841743746689915426564050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((934564578459 : Int)-1) * 70811005583129841743746689915426564050000000 < (60188047048563646812055389320190161896325281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39862803536897333372224465845993430190605055 rfl
  have hInt18 : (60188047048563646812055389320190161896325281 : Int) * 1099511627776 ≤ (934564578459 : Int) * 70811005583129841743746689915426564050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30948202046232508371522224069433133859394944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK)) = N3.frac (934564578459) 1099511627776 := root129_rup_cert (934564578459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P06LogUp = N3.frac (934564578459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (934564578459 : Int) * 1099511627776 = (934564578459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P06LogArgument / pow2z q11EdgeS004G025082P06LogK)) = q11EdgeS004G025082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P06LogY_exact : logCoordinate q11EdgeS004G025082P06LogDown = q11EdgeS004G025082P06LogY := by
  have hBridge1 : q11EdgeS004G025082P06LogDown = N3.frac (467282289229) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((467282289229 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-82473524659 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P06LogDown - (1 : Rat)) = N3.frac (-82473524659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((467282289229 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1017038103117 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P06LogDown + (1 : Rat)) = N3.frac (1017038103117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-82473524659 : Int) * 549755813888 * (1017038103117 : Int) = (-82473524659 : Int) * 549755813888 * (1017038103117 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P06LogDown - (1 : Rat)) / (q11EdgeS004G025082P06LogDown + (1 : Rat))) = N3.frac (-82473524659) (1017038103117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P06LogDown = ((q11EdgeS004G025082P06LogDown - (1 : Rat)) / (q11EdgeS004G025082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P06LogDown = N3.frac (-82473524659) (1017038103117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt23 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-82473524659 : Int) * 1017038103117 = (-82473524659 : Int) * 1017038103117 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P06LogDown = q11EdgeS004G025082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P06LogH0 : Rat := ((16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164 : Rat) / 16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995)
def q11EdgeS004G025082P06LogH1 : Rat := ((5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449 : Rat) / 16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955)
def q11EdgeS004G025082P06LogH2 : Rat := ((3170997349147737603224993625099743090608225395181623927762941804879258144 : Rat) / 15780483636065091250812774769593085024065990335611492769774989167259025595)
def q11EdgeS004G025082P06LogH3 : Rat := ((438132309379805072539942127567259233152435263205 : Rat) / 3051236401675812219490432306700458333812452360871)
def q11EdgeS004G025082P06LogH4 : Rat := ((141225289821446776615668 : Rat) / 1264225726123342308474731)
def q11EdgeS004G025082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P06LogP1 : Rat := ((6801882269678681066281 : Rat) / 1034366503191825525115689)
def q11EdgeS004G025082P06LogP2 : Rat := ((46265602410569205783546103332906315115170961 : Rat) / 1069914062925284804236904834817043831336833944721)
def q11EdgeS004G025082P06LogP3 : Rat := ((314693180732453927392652404729457650515307518386633324131087466041 : Rat) / 1106683267983785620186869918906528040648783737822104687750453785755827769)
def q11EdgeS004G025082P06LogP4 : Rat := ((2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521 : Rat) / 1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841)
def q11EdgeS004G025082P06LogP5 : Rat := ((14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401 : Rat) / 1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449)
def q11EdgeS004G025082P06LogP6 : Rat := ((99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681 : Rat) / 1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361)
theorem q11EdgeS004G025082P06LogH6_exact : hsum (q11EdgeS004G025082P06LogY ^ 2) 6 0 = q11EdgeS004G025082P06LogH6 := by
  have hBridge1 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt2 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge6 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge8 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P06LogH5_exact : hsum (q11EdgeS004G025082P06LogY ^ 2) 5 1 = q11EdgeS004G025082P06LogH5 := by
  have hBridge1 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt2 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge6 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge8 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6801882269678681066281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1034366503191825525115689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH6)) = q11EdgeS004G025082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 5 0 q11EdgeS004G025082P06LogH6 q11EdgeS004G025082P06LogH5 q11EdgeS004G025082P06LogH6_exact hBridge32
theorem q11EdgeS004G025082P06LogH4_exact : hsum (q11EdgeS004G025082P06LogY ^ 2) 4 2 = q11EdgeS004G025082P06LogH4 := by
  have hBridge1 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt2 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge6 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge8 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogH4 = N3.frac (141225289821446776615668) (1264225726123342308474731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11378031535110080776272579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6801882269678681066281 : Int) * (1 : Int) * (11378031535110080776272579 : Int) = (6801882269678681066281 : Int) * 1034366503191825525115689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH5) = N3.frac (6801882269678681066281) (11378031535110080776272579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11378031535110080776272579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1264225726123342308474731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11378031535110080776272579 + (6801882269678681066281 : Int) * 9) * (1264225726123342308474731 : Int) = (141225289821446776615668 : Int) * 9 * 11378031535110080776272579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH5)) = N3.frac (141225289821446776615668) (1264225726123342308474731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1264225726123342308474731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1264225726123342308474731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141225289821446776615668 : Int) * 1264225726123342308474731 = (141225289821446776615668 : Int) * 1264225726123342308474731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH5)) = q11EdgeS004G025082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 4 1 q11EdgeS004G025082P06LogH5 q11EdgeS004G025082P06LogH4 q11EdgeS004G025082P06LogH5_exact hBridge32
theorem q11EdgeS004G025082P06LogH3_exact : hsum (q11EdgeS004G025082P06LogY ^ 2) 3 3 = q11EdgeS004G025082P06LogH3 := by
  have hBridge1 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt2 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge6 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge8 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogH3 = N3.frac (438132309379805072539942127567259233152435263205) (3051236401675812219490432306700458333812452360871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P06LogH4 = N3.frac (141225289821446776615668) (1264225726123342308474731) := rfl
  have hInt19 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1264225726123342308474731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (435890914525116031355776043814351190544636051553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6801882269678681066281 : Int) * (141225289821446776615668 : Int) * (435890914525116031355776043814351190544636051553 : Int) = (320199264955577312023726250415434658257030236 : Int) * 1034366503191825525115689 * 1264225726123342308474731 := rfl
  have hBridge23 : ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH4) = N3.frac (320199264955577312023726250415434658257030236) (435890914525116031355776043814351190544636051553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (435890914525116031355776043814351190544636051553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3051236401675812219490432306700458333812452360871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 435890914525116031355776043814351190544636051553 + (320199264955577312023726250415434658257030236 : Int) * 7) * (3051236401675812219490432306700458333812452360871 : Int) = (438132309379805072539942127567259233152435263205 : Int) * 7 * 435890914525116031355776043814351190544636051553 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH4)) = N3.frac (438132309379805072539942127567259233152435263205) (3051236401675812219490432306700458333812452360871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3051236401675812219490432306700458333812452360871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3051236401675812219490432306700458333812452360871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438132309379805072539942127567259233152435263205 : Int) * 3051236401675812219490432306700458333812452360871 = (438132309379805072539942127567259233152435263205 : Int) * 3051236401675812219490432306700458333812452360871 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH4)) = q11EdgeS004G025082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 3 2 q11EdgeS004G025082P06LogH4 q11EdgeS004G025082P06LogH3 q11EdgeS004G025082P06LogH4_exact hBridge32
theorem q11EdgeS004G025082P06LogH2_exact : hsum (q11EdgeS004G025082P06LogY ^ 2) 2 4 = q11EdgeS004G025082P06LogH2 := by
  have hBridge1 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt2 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge6 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge8 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogH2 = N3.frac (3170997349147737603224993625099743090608225395181623927762941804879258144) (15780483636065091250812774769593085024065990335611492769774989167259025595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P06LogH3 = N3.frac (438132309379805072539942127567259233152435263205) (3051236401675812219490432306700458333812452360871) := rfl
  have hInt19 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3051236401675812219490432306700458333812452360871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3156096727213018250162554953918617004813198067122298553954997833451805119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6801882269678681066281 : Int) * (438132309379805072539942127567259233152435263205 : Int) * (3156096727213018250162554953918617004813198067122298553954997833451805119 : Int) = (2980124386943870612487734236225217159005465611865074761588794285490605 : Int) * 1034366503191825525115689 * 3051236401675812219490432306700458333812452360871 := rfl
  have hBridge23 : ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH3) = N3.frac (2980124386943870612487734236225217159005465611865074761588794285490605) (3156096727213018250162554953918617004813198067122298553954997833451805119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3156096727213018250162554953918617004813198067122298553954997833451805119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15780483636065091250812774769593085024065990335611492769774989167259025595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3156096727213018250162554953918617004813198067122298553954997833451805119 + (2980124386943870612487734236225217159005465611865074761588794285490605 : Int) * 5) * (15780483636065091250812774769593085024065990335611492769774989167259025595 : Int) = (3170997349147737603224993625099743090608225395181623927762941804879258144 : Int) * 5 * 3156096727213018250162554953918617004813198067122298553954997833451805119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH3)) = N3.frac (3170997349147737603224993625099743090608225395181623927762941804879258144) (15780483636065091250812774769593085024065990335611492769774989167259025595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15780483636065091250812774769593085024065990335611492769774989167259025595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15780483636065091250812774769593085024065990335611492769774989167259025595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3170997349147737603224993625099743090608225395181623927762941804879258144 : Int) * 15780483636065091250812774769593085024065990335611492769774989167259025595 = (3170997349147737603224993625099743090608225395181623927762941804879258144 : Int) * 15780483636065091250812774769593085024065990335611492769774989167259025595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH3)) = q11EdgeS004G025082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 2 3 q11EdgeS004G025082P06LogH3 q11EdgeS004G025082P06LogH2 q11EdgeS004G025082P06LogH3_exact hBridge32
theorem q11EdgeS004G025082P06LogH1_exact : hsum (q11EdgeS004G025082P06LogY ^ 2) 1 5 = q11EdgeS004G025082P06LogH1 := by
  have hBridge1 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt2 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge6 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge8 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogH1 = N3.frac (5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449) (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P06LogH2 = N3.frac (3170997349147737603224993625099743090608225395181623927762941804879258144) (15780483636065091250812774769593085024065990335611492769774989167259025595) := rfl
  have hInt19 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15780483636065091250812774769593085024065990335611492769774989167259025595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6801882269678681066281 : Int) * (3170997349147737603224993625099743090608225395181623927762941804879258144 : Int) * (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) = (21568750646366094526934452359359513862295469946754558636907937824838380318680254301630173042464 : Int) * 1034366503191825525115689 * 15780483636065091250812774769593085024065990335611492769774989167259025595 := rfl
  have hBridge23 : ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH2) = N3.frac (21568750646366094526934452359359513862295469946754558636907937824838380318680254301630173042464) (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 + (21568750646366094526934452359359513862295469946754558636907937824838380318680254301630173042464 : Int) * 3) * (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) = (5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449 : Int) * 3 * 16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH2)) = N3.frac (5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449) (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449 : Int) * 16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 = (5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449 : Int) * 16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH2)) = q11EdgeS004G025082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 1 4 q11EdgeS004G025082P06LogH2 q11EdgeS004G025082P06LogH1 q11EdgeS004G025082P06LogH2_exact hBridge32
theorem q11EdgeS004G025082P06LogH0_exact : hsum (q11EdgeS004G025082P06LogY ^ 2) 0 6 = q11EdgeS004G025082P06LogH0 := by
  have hBridge1 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt2 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge6 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge8 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P06LogH0 = N3.frac (16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164) (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P06LogH1 = N3.frac (5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449) (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955) := rfl
  have hInt19 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6801882269678681066281 : Int) * (5462503309750523653709210845987170056503640781983023487638478202602488318921653055141744102062449 : Int) * (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) = (37155304410653199224454754352700101026485465012909188064253540602655604760939242237407903173116638360598566778570182169 : Int) * 1034366503191825525115689 * 16322803677312472677546829180883431627924035936108806787004710794332949815808918402520341787059955 := rfl
  have hBridge23 : ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH1) = N3.frac (37155304410653199224454754352700101026485465012909188064253540602655604760939242237407903173116638360598566778570182169) (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 + (37155304410653199224454754352700101026485465012909188064253540602655604760939242237407903173116638360598566778570182169 : Int) * 1) * (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) = (16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164 : Int) * 1 * 16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH1)) = N3.frac (16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164) (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164 : Int) * 16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 = (16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164 : Int) * 16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P06LogY ^ 2) * q11EdgeS004G025082P06LogH1)) = q11EdgeS004G025082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 0 5 q11EdgeS004G025082P06LogH1 q11EdgeS004G025082P06LogH0 q11EdgeS004G025082P06LogH1_exact hBridge32
theorem q11EdgeS004G025082P06LogP0_exact : (q11EdgeS004G025082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P06LogP0 := by
  have hBridge1 : q11EdgeS004G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P06LogP1_exact : (q11EdgeS004G025082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P06LogP1 := by
  have hBridge1 : q11EdgeS004G025082P06LogP1 = N3.frac (6801882269678681066281) (1034366503191825525115689) := rfl
  have hBridge2 : q11EdgeS004G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt4 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge8 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge10 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6801882269678681066281 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1 * 1034366503191825525115689 := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogP0 * (q11EdgeS004G025082P06LogY ^ 2)) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6801882269678681066281 : Int) * 1034366503191825525115689 = (6801882269678681066281 : Int) * 1034366503191825525115689 := rfl
  have hBridge19 : (q11EdgeS004G025082P06LogP0 * (q11EdgeS004G025082P06LogY ^ 2)) = q11EdgeS004G025082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 0 q11EdgeS004G025082P06LogP0 q11EdgeS004G025082P06LogP1 q11EdgeS004G025082P06LogP0_exact hBridge19
theorem q11EdgeS004G025082P06LogP2_exact : (q11EdgeS004G025082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P06LogP2 := by
  have hBridge1 : q11EdgeS004G025082P06LogP2 = N3.frac (46265602410569205783546103332906315115170961) (1069914062925284804236904834817043831336833944721) := rfl
  have hBridge2 : q11EdgeS004G025082P06LogP1 = N3.frac (6801882269678681066281) (1034366503191825525115689) := rfl
  have hBridge3 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt4 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge8 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge10 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge9.trans hBridge8
  have hInt11 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1069914062925284804236904834817043831336833944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6801882269678681066281 : Int) * (6801882269678681066281 : Int) * (1069914062925284804236904834817043831336833944721 : Int) = (46265602410569205783546103332906315115170961 : Int) * 1034366503191825525115689 * 1034366503191825525115689 := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogP1 * (q11EdgeS004G025082P06LogY ^ 2)) = N3.frac (46265602410569205783546103332906315115170961) (1069914062925284804236904834817043831336833944721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1069914062925284804236904834817043831336833944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069914062925284804236904834817043831336833944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46265602410569205783546103332906315115170961 : Int) * 1069914062925284804236904834817043831336833944721 = (46265602410569205783546103332906315115170961 : Int) * 1069914062925284804236904834817043831336833944721 := rfl
  have hBridge19 : (q11EdgeS004G025082P06LogP1 * (q11EdgeS004G025082P06LogY ^ 2)) = q11EdgeS004G025082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 1 q11EdgeS004G025082P06LogP1 q11EdgeS004G025082P06LogP2 q11EdgeS004G025082P06LogP1_exact hBridge19
theorem q11EdgeS004G025082P06LogP3_exact : (q11EdgeS004G025082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P06LogP3 := by
  have hBridge1 : q11EdgeS004G025082P06LogP3 = N3.frac (314693180732453927392652404729457650515307518386633324131087466041) (1106683267983785620186869918906528040648783737822104687750453785755827769) := rfl
  have hBridge2 : q11EdgeS004G025082P06LogP2 = N3.frac (46265602410569205783546103332906315115170961) (1069914062925284804236904834817043831336833944721) := rfl
  have hBridge3 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt4 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge8 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge10 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge9.trans hBridge8
  have hInt11 : (1069914062925284804236904834817043831336833944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1106683267983785620186869918906528040648783737822104687750453785755827769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46265602410569205783546103332906315115170961 : Int) * (6801882269678681066281 : Int) * (1106683267983785620186869918906528040648783737822104687750453785755827769 : Int) = (314693180732453927392652404729457650515307518386633324131087466041 : Int) * 1069914062925284804236904834817043831336833944721 * 1034366503191825525115689 := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogP2 * (q11EdgeS004G025082P06LogY ^ 2)) = N3.frac (314693180732453927392652404729457650515307518386633324131087466041) (1106683267983785620186869918906528040648783737822104687750453785755827769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1106683267983785620186869918906528040648783737822104687750453785755827769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1106683267983785620186869918906528040648783737822104687750453785755827769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314693180732453927392652404729457650515307518386633324131087466041 : Int) * 1106683267983785620186869918906528040648783737822104687750453785755827769 = (314693180732453927392652404729457650515307518386633324131087466041 : Int) * 1106683267983785620186869918906528040648783737822104687750453785755827769 := rfl
  have hBridge19 : (q11EdgeS004G025082P06LogP2 * (q11EdgeS004G025082P06LogY ^ 2)) = q11EdgeS004G025082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 2 q11EdgeS004G025082P06LogP2 q11EdgeS004G025082P06LogP3 q11EdgeS004G025082P06LogP2_exact hBridge19
theorem q11EdgeS004G025082P06LogP4_exact : (q11EdgeS004G025082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P06LogP4 := by
  have hBridge1 : q11EdgeS004G025082P06LogP4 = N3.frac (2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521) (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841) := rfl
  have hBridge2 : q11EdgeS004G025082P06LogP3 = N3.frac (314693180732453927392652404729457650515307518386633324131087466041) (1106683267983785620186869918906528040648783737822104687750453785755827769) := rfl
  have hBridge3 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt4 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge8 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge10 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge9.trans hBridge8
  have hInt11 : (1106683267983785620186869918906528040648783737822104687750453785755827769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314693180732453927392652404729457650515307518386633324131087466041 : Int) * (6801882269678681066281 : Int) * (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 : Int) = (2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521 : Int) * 1106683267983785620186869918906528040648783737822104687750453785755827769 * 1034366503191825525115689 := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogP3 * (q11EdgeS004G025082P06LogY ^ 2)) = N3.frac (2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521) (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521 : Int) * 1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 = (2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521 : Int) * 1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 := rfl
  have hBridge19 : (q11EdgeS004G025082P06LogP3 * (q11EdgeS004G025082P06LogY ^ 2)) = q11EdgeS004G025082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 3 q11EdgeS004G025082P06LogP3 q11EdgeS004G025082P06LogP4 q11EdgeS004G025082P06LogP3_exact hBridge19
theorem q11EdgeS004G025082P06LogP5_exact : (q11EdgeS004G025082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P06LogP5 := by
  have hBridge1 : q11EdgeS004G025082P06LogP5 = N3.frac (14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401) (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449) := rfl
  have hBridge2 : q11EdgeS004G025082P06LogP4 = N3.frac (2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521) (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841) := rfl
  have hBridge3 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt4 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge8 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge10 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge9.trans hBridge8
  have hInt11 : (1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2140505966412867105042357068634061223233056007978994649703029984191471456301780257663521 : Int) * (6801882269678681066281 : Int) * (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 : Int) = (14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401 : Int) * 1144716102045290291672115293204812088192075247467370865582148549212960116952833238618309683767841 * 1034366503191825525115689 := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogP4 * (q11EdgeS004G025082P06LogY ^ 2)) = N3.frac (14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401) (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401 : Int) * 1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 = (14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401 : Int) * 1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 := rfl
  have hBridge19 : (q11EdgeS004G025082P06LogP4 * (q11EdgeS004G025082P06LogY ^ 2)) = q11EdgeS004G025082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 4 q11EdgeS004G025082P06LogP4 q11EdgeS004G025082P06LogP5 q11EdgeS004G025082P06LogP4_exact hBridge19
theorem q11EdgeS004G025082P06LogP6_exact : (q11EdgeS004G025082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P06LogP6 := by
  have hBridge1 : q11EdgeS004G025082P06LogP6 = N3.frac (99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681) (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361) := rfl
  have hBridge2 : q11EdgeS004G025082P06LogP5 = N3.frac (14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401) (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449) := rfl
  have hBridge3 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hInt4 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge8 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge10 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge9.trans hBridge8
  have hInt11 : (1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14559469581085111166906896058637333610779476686535491853922283097758166469306269869365022980198782353996835401 : Int) * (6801882269678681066281 : Int) * (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 : Int) = (99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681 : Int) * 1184055991619963833999958363552005374968161823535046649692076384040185702600070727720222318575541413273886706946942757449 * 1034366503191825525115689 := rfl
  have hBridge15 : (q11EdgeS004G025082P06LogP5 * (q11EdgeS004G025082P06LogY ^ 2)) = N3.frac (99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681) (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681 : Int) * 1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 = (99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681 : Int) * 1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 := rfl
  have hBridge19 : (q11EdgeS004G025082P06LogP5 * (q11EdgeS004G025082P06LogY ^ 2)) = q11EdgeS004G025082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06LogY ^ 2) 5 q11EdgeS004G025082P06LogP5 q11EdgeS004G025082P06LogP6 q11EdgeS004G025082P06LogP5_exact hBridge19
def q11EdgeS004G025082P06LogPositive : QI := ⟨((145852010849 : Rat) / 274877906944), ((291704021699 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P06LogPositive_exact : logPos q11EdgeS004G025082P06LogArgument q11EdgeS004G025082P06LogK = q11EdgeS004G025082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P06LogArgument q11EdgeS004G025082P06LogK q11EdgeS004G025082P06LogDown q11EdgeS004G025082P06LogUp q11EdgeS004G025082P06LogY q11EdgeS004G025082P06LogH0 q11EdgeS004G025082P06LogP6 q11EdgeS004G025082P06LogPositive
    q11EdgeS004G025082P06LogDown_exact q11EdgeS004G025082P06LogUp_exact q11EdgeS004G025082P06LogY_exact q11EdgeS004G025082P06LogH0_exact q11EdgeS004G025082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P06LogDown = N3.frac (467282289229) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P06LogUp = N3.frac (934564578459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P06LogY = N3.frac (-82473524659) (1017038103117) := rfl
  have hBridge7 : q11EdgeS004G025082P06LogH0 = N3.frac (16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164) (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995) := rfl
  have hBridge8 : q11EdgeS004G025082P06LogP6 = N3.frac (99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681) (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (467282289229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467282289228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1017038103117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017038103116 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-82473524659 : Int) * 1 < (0 : Int) * 1017038103117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82473524658 rfl
  have hBridge16 : q11EdgeS004G025082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082P06LogY) = N3.frac (82473524659) (1017038103117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-82473524659) (1017038103117))
  have hInt18 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-82473524659 : Int) * (16920916666399026387742379567964628595942867022827463267006824201916414697391577396766503927305836790599353462133124316164 : Int) * (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 : Int) = (-1395527637939144179523062836637868562947270590762318707653904016938031422602194281411129288513878273984125197148693251029864166288076 : Int) * 1017038103117 * 16883761361988373188517924813611928494916381557814554078942570661313759092630638154529096024132720152238754895354554133995 := rfl
  have hBridge22 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0) = N3.frac (-1395527637939144179523062836637868562947270590762318707653904016938031422602194281411129288513878273984125197148693251029864166288076) (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1395527637939144179523062836637868562947270590762318707653904016938031422602194281411129288513878273984125197148693251029864166288076 : Int) * (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 : Int) = (-2791055275878288359046125673275737125894541181524637415307808033876062845204388562822258577027756547968250394297386502059728332576152 : Int) * 1 * 17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) = N3.frac (-2791055275878288359046125673275737125894541181524637415307808033876062845204388562822258577027756547968250394297386502059728332576152) (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1245615235891909842969028050948078505309200867688391645405668212484559382864560014472997807413139678301169106971079216613945682301553844628103184850813714237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82473524659 : Int) * (99031797999508911765854543510841056166326691618083168153557003913810430742417105935027176391091032161648533953521824321050328213681 : Int) * (1245615235891909842969028050948078505309200867688391645405668212484559382864560014472997807413139678301169106971079216613945682301553844628103184850813714237 : Int) = (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779 : Int) * 1017038103117 * 1224747855635271458319886851205467317401146760725106750893118428848151549233870034476608998177697994776483257857086083474560451679586946391517361 := rfl
  have hBridge32 : ((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) = N3.frac (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779) (1245615235891909842969028050948078505309200867688391645405668212484559382864560014472997807413139678301169106971079216613945682301553844628103184850813714237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1017038103117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-82473524659 : Int) * (-82473524659 : Int) * (1034366503191825525115689 : Int) = (6801882269678681066281 : Int) * 1017038103117 * 1017038103117 := rfl
  have hBridge37 : (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) = N3.frac (6801882269678681066281) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082P06LogY ^ 2) = (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogY) := pow_two q11EdgeS004G025082P06LogY
  have hBridge39 : (q11EdgeS004G025082P06LogY ^ 2) = N3.frac (6801882269678681066281) (1034366503191825525115689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1034366503191825525115689 - (6801882269678681066281 : Int) * 1) * (1034366503191825525115689 : Int) = (1027564620922146844049408 : Int) * 1 * 1034366503191825525115689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2)) = N3.frac (1027564620922146844049408) (1034366503191825525115689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1245615235891909842969028050948078505309200867688391645405668212484559382864560014472997807413139678301169106971079216613945682301553844628103184850813714237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1034366503191825525115689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1237424204800212202604213615604761926398405414699674537191549232601392554714578600106776205838845888893014551339795965681470128685061174434154347023212478464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1027564620922146844049408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779 : Int) * 1034366503191825525115689 * (1237424204800212202604213615604761926398405414699674537191549232601392554714578600106776205838845888893014551339795965681470128685061174434154347023212478464 : Int) = (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779 : Int) * 1245615235891909842969028050948078505309200867688391645405668212484559382864560014472997807413139678301169106971079216613945682301553844628103184850813714237 * (1027564620922146844049408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))) = N3.frac (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779) (1237424204800212202604213615604761926398405414699674537191549232601392554714578600106776205838845888893014551339795965681470128685061174434154347023212478464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1237424204800212202604213615604761926398405414699674537191549232601392554714578600106776205838845888893014551339795965681470128685061174434154347023212478464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779 : Int) * (618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 : Int) = (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779 : Int) * 1 * 1237424204800212202604213615604761926398405414699674537191549232601392554714578600106776205838845888893014551339795965681470128685061174434154347023212478464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2)))) = N3.frac (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779) (618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G025082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G025082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((934564578459 : Int) * 549755813888 - (467282289229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G025082P06LogUp - q11EdgeS004G025082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (934564578458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (467282289229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (934564578458 : Int) = (1 : Int) * 1099511627776 * (467282289229 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082P06LogUp - q11EdgeS004G025082P06LogDown) / q11EdgeS004G025082P06LogDown) = N3.frac (1) (934564578458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2791055275878288359046125673275737125894541181524637415307808033876062845204388562822258577027756547968250394297386502059728332576152 : Int) * 618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 - (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779 : Int) * 17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415) * (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 : Int) = (-5531122909023809688976836094016893868106472807580770392220543712493532510352652081158932311998134702382376991018530961090970569923985140609660278188869429733 : Int) * 17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 * 618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) = N3.frac (-5531122909023809688976836094016893868106472807580770392220543712493532510352652081158932311998134702382376991018530961090970569923985140609660278188869429733) (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3245274127197822148477160876191230104060759439872841813351402654317693257775393629354128423744989580589094177421988397239725927242201070493626074136576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5531122909023809688976836094016893868106472807580770392220543712493532510352652081158932311998134702382376991018530961090970569923985140609660278188869429733 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760) * (3245274127197822148477160876191230104060759439872841813351402654317693257775393629354128423744989580589094177421988397239725927242201070493626074136576000000000000000000000 : Int) = (1721963625489084688191246535040608588006867343100342374574846443396973811311420412357918248363759025282994131420214692827290981413439742559879573963239244241568325091233067 : Int) * 34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) + ((q11EdgeS004G025082P06LogK : Rat) * L2.lo)) = N3.frac (1721963625489084688191246535040608588006867343100342374574846443396973811311420412357918248363759025282994131420214692827290981413439742559879573963239244241568325091233067) (3245274127197822148477160876191230104060759439872841813351402654317693257775393629354128423744989580589094177421988397239725927242201070493626074136576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2791055275878288359046125673275737125894541181524637415307808033876062845204388562822258577027756547968250394297386502059728332576152 : Int) * 618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 + (8167501434337605104411459928448538279563148406613870779025227060847804070486148863595879083925788868897482439106980938036810176711063374659779 : Int) * 17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415) * (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 : Int) = (-5531122909022911263819058957455408607514343468370018445895816186707839735375958822711178835623139155683145154242952238022668802020801091490222061217656854043 : Int) * 17171428629076751455058971296989101537833997477089115548502967138562281802741775322199477342768688158686302739665293571605565445162415 * 618712102400106101302106807802380963199202707349837268595774616300696277357289300053388102919422944446507275669897982840735064342530587217077173511606239232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) = N3.frac (-5531122909022911263819058957455408607514343468370018445895816186707839735375958822711178835623139155683145154242952238022668802020801091490222061217656854043) (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934564578458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4861309376000833653087982061304421853708021272034435681823943413791185036378701643276620808652608849222557165977769865177204076977026042419892077591191879680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5531122909022911263819058957455408607514343468370018445895816186707839735375958822711178835623139155683145154242952238022668802020801091490222061217656854043 : Int) * 934564578458 + (1 : Int) * 34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760) * (4861309376000833653087982061304421853708021272034435681823943413791185036378701643276620808652608849222557165977769865177204076977026042419892077591191879680 : Int) = (-790160415569499925372454536247277435939781078931338540309470700866634661085145809489935602085384108123647788888380570239828176686636059089790412066845658189 : Int) * 34029165632005835571615874429130952975956148904241049772767603896538295254650911502936345660568261944557900161844389056240428538839182296939244543138343157760 * 934564578458 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) + ((q11EdgeS004G025082P06LogUp - q11EdgeS004G025082P06LogDown) / q11EdgeS004G025082P06LogDown)) = N3.frac (-790160415569499925372454536247277435939781078931338540309470700866634661085145809489935602085384108123647788888380570239828176686636059089790412066845658189) (4861309376000833653087982061304421853708021272034435681823943413791185036378701643276620808652608849222557165977769865177204076977026042419892077591191879680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4861309376000833653087982061304421853708021272034435681823943413791185036378701643276620808652608849222557165977769865177204076977026042419892077591191879680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (463610589599688878353880125170175729151537062838977401907343236331099036825056232764875489106427082941299168203141199605675132463171581499089439162368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-790160415569499925372454536247277435939781078931338540309470700866634661085145809489935602085384108123647788888380570239828176686636059089790412066845658189 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4861309376000833653087982061304421853708021272034435681823943413791185036378701643276620808652608849222557165977769865177204076977026042419892077591191879680) * (463610589599688878353880125170175729151537062838977401907343236331099036825056232764875489106427082941299168203141199605675132463171581499089439162368000000000000000000000 : Int) = (245994803641806123889540655588223178861870226738498927806474778279516806523816772484262823985206967680402311024546836428198486253808798530879029733665528193956194265253699 : Int) * 4861309376000833653087982061304421853708021272034435681823943413791185036378701643276620808652608849222557165977769865177204076977026042419892077591191879680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) + ((q11EdgeS004G025082P06LogUp - q11EdgeS004G025082P06LogDown) / q11EdgeS004G025082P06LogDown)) + ((q11EdgeS004G025082P06LogK : Rat) * L2.hi)) = N3.frac (245994803641806123889540655588223178861870226738498927806474778279516806523816772484262823985206967680402311024546836428198486253808798530879029733665528193956194265253699) (463610589599688878353880125170175729151537062838977401907343236331099036825056232764875489106427082941299168203141199605675132463171581499089439162368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3245274127197822148477160876191230104060759439872841813351402654317693257775393629354128423744989580589094177421988397239725927242201070493626074136576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (583408043396 : Int) * 3245274127197822148477160876191230104060759439872841813351402654317693257775393629354128423744989580589094177421988397239725927242201070493626074136576000000000000000000000 ≤ (1721963625489084688191246535040608588006867343100342374574846443396973811311420412357918248363759025282994131420214692827290981413439742559879573963239244241568325091233067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422901758021455165172815116614524760702177406140076977004547324619077915112544689197376385225921383157193320484028234631311848200519717585924782918727684183613204166868992 rfl
  have hInt115 : (1721963625489084688191246535040608588006867343100342374574846443396973811311420412357918248363759025282994131420214692827290981413439742559879573963239244241568325091233067 : Int) * 1099511627776 < ((583408043396 : Int)+1) * 3245274127197822148477160876191230104060759439872841813351402654317693257775393629354128423744989580589094177421988397239725927242201070493626074136576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2822372369176366983304345759576705343358582033732764836346855329698615342662848940156752038519068197431900856937960162608414079041681352907701291217848315816386795833131007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) + ((q11EdgeS004G025082P06LogK : Rat) * L2.lo))) = N3.frac (583408043396) 1099511627776 := root129_rdn_cert (583408043396 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (463610589599688878353880125170175729151537062838977401907343236331099036825056232764875489106427082941299168203141199605675132463171581499089439162368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((583408043398 : Int)-1) * 463610589599688878353880125170175729151537062838977401907343236331099036825056232764875489106427082941299168203141199605675132463171581499089439162368000000000000000000000 < (245994803641806123889540655588223178861870226738498927806474778279516806523816772484262823985206967680402311024546836428198486253808798530879029733665528193956194265253699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155698122015216658119784363032075314901111484266179183971958723013727884686652297473476022302584402533518922653374400586742829079745543782907178391500601827170905095143423 rfl
  have hInt119 : (245994803641806123889540655588223178861870226738498927806474778279516806523816772484262823985206967680402311024546836428198486253808798530879029733665528193956194265253699 : Int) * 1099511627776 ≤ (583408043398 : Int) * 463610589599688878353880125170175729151537062838977401907343236331099036825056232764875489106427082941299168203141199605675132463171581499089439162368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307912467584472220234095762138100414250425578572798217935384513317371152138403935291399466803842680407780245549766799018932303383426037716182260770867398172829094904856576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) + ((q11EdgeS004G025082P06LogUp - q11EdgeS004G025082P06LogDown) / q11EdgeS004G025082P06LogDown)) + ((q11EdgeS004G025082P06LogK : Rat) * L2.hi))) = N3.frac (583408043398) 1099511627776 := root129_rup_cert (583408043398 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082P06LogPositive.lo = N3.frac (145852010849) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G025082P06LogPositive.hi = N3.frac (291704021699) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (583408043396 : Int) * 274877906944 = (145852010849 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) + ((q11EdgeS004G025082P06LogK : Rat) * L2.lo))) = q11EdgeS004G025082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (583408043398 : Int) * 549755813888 = (291704021699 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082P06LogY * q11EdgeS004G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P06LogY) * q11EdgeS004G025082P06LogP6) / ((1 : Rat) - (q11EdgeS004G025082P06LogY ^ 2))))) + ((q11EdgeS004G025082P06LogUp - q11EdgeS004G025082P06LogDown) / q11EdgeS004G025082P06LogDown)) + ((q11EdgeS004G025082P06LogK : Rat) * L2.hi))) = q11EdgeS004G025082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082P06LogValue : QI := ⟨((145852010849 : Rat) / 274877906944), ((291704021699 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P06LogValue_exact : logI q11EdgeS004G025082P06LogArgument = q11EdgeS004G025082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P06LogArgument q11EdgeS004G025082P06LogK q11EdgeS004G025082P06LogPositive q11EdgeS004G025082P06LogValue q11EdgeS004G025082P06LogK_exact q11EdgeS004G025082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P06LogArgument = N3.frac (60188047048563646812055389320190161896325281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (60188047048563646812055389320190161896325281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60188047048563646812055389320190161896325280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P06LogPositive.lo = N3.frac (145852010849) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G025082P06LogPositive.hi = N3.frac (291704021699) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G025082P06LogValue.lo = N3.frac (145852010849) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G025082P06LogValue.hi = N3.frac (291704021699) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145852010849 : Int) * 274877906944 = (145852010849 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G025082P06LogPositive.lo = q11EdgeS004G025082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291704021699 : Int) * 549755813888 = (291704021699 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G025082P06LogPositive.hi = q11EdgeS004G025082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P06AtanMagnitude : Rat := ((5939019769947546131409 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082P06AtanReduced : Rat := ((4991602069550000000000 : Rat) / 5939019769947546131409)
def q11EdgeS004G025082P06AtanRatio : Rat := ((2149348968357361605773 : Rat) / 38730885288440184525636)
def q11EdgeS004G025082P06AtanDown : Rat := ((30508393563 : Rat) / 549755813888)
def q11EdgeS004G025082P06AtanUp : Rat := ((61016787127 : Rat) / 1099511627776)
def q11EdgeS004G025082P06AtanIndex : Nat := 3
theorem q11EdgeS004G025082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P06AtanArgument = q11EdgeS004G025082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P06AtanArgument = N3.frac (5939019769947546131409) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (5939019769947546131409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5939019769947546131409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P06AtanMagnitude = N3.frac (5939019769947546131409) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5939019769947546131409 : Int) * 4991602069550000000000 = (5939019769947546131409 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P06AtanArgument = q11EdgeS004G025082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P06AtanMagnitude = q11EdgeS004G025082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P06AtanMagnitude = N3.frac (5939019769947546131409) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (5939019769947546131409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947417700397546131408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5939019769947546131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5939019769947546131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (5939019769947546131409 : Int) = (4991602069550000000000 : Int) * 1 * (5939019769947546131409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P06AtanMagnitude) = N3.frac (4991602069550000000000) (5939019769947546131409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P06AtanReduced = N3.frac (4991602069550000000000) (5939019769947546131409) := rfl
  have hInt14 : (5939019769947546131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5939019769947546131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 5939019769947546131409 = (4991602069550000000000 : Int) * 5939019769947546131409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P06AtanMagnitude) = q11EdgeS004G025082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P06AtanIndex_exact : atIdx q11EdgeS004G025082P06AtanReduced = q11EdgeS004G025082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P06AtanReduced = N3.frac (4991602069550000000000) (5939019769947546131409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5939019769947546131409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5939019769947546131408 rfl
  have hInt12 : (1 : Int) * 5939019769947546131409 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33993796786452453868591 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5939019769947546131409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5939019769947546131408 rfl
  have hInt24 : (3 : Int) * 5939019769947546131409 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22115757246557361605773 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5939019769947546131409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5939019769947546131408 rfl
  have hInt36 : (5 : Int) * 5939019769947546131409 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10237717706662269342955 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G025082P06AtanIndex]
theorem q11EdgeS004G025082P06AtanRatio_exact : (q11EdgeS004G025082P06AtanReduced - (q11EdgeS004G025082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P06AtanReduced * ((q11EdgeS004G025082P06AtanIndex : Rat) / 4)) = q11EdgeS004G025082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P06AtanReduced = N3.frac (4991602069550000000000) (5939019769947546131409) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G025082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G025082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5939019769947546131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23756079079790184525636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 4 - (3 : Int) * 5939019769947546131409) * (23756079079790184525636 : Int) = (2149348968357361605773 : Int) * 5939019769947546131409 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082P06AtanReduced - ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2149348968357361605773) (23756079079790184525636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5939019769947546131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1979673256649182043803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (3 : Int) * (1979673256649182043803 : Int) = (1247900517387500000000 : Int) * 5939019769947546131409 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082P06AtanReduced * ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247900517387500000000) (1979673256649182043803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1979673256649182043803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1979673256649182043803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1979673256649182043803 + (1247900517387500000000 : Int) * 1) * (1979673256649182043803 : Int) = (3227573774036682043803 : Int) * 1 * 1979673256649182043803 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P06AtanReduced * ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3227573774036682043803) (1979673256649182043803) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23756079079790184525636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1979673256649182043803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38730885288440184525636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3227573774036682043803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2149348968357361605773 : Int) * 1979673256649182043803 * (38730885288440184525636 : Int) = (2149348968357361605773 : Int) * 23756079079790184525636 * (3227573774036682043803 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P06AtanReduced - ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P06AtanReduced * ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2149348968357361605773) (38730885288440184525636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P06AtanRatio = N3.frac (2149348968357361605773) (38730885288440184525636) := rfl
  have hInt35 : (38730885288440184525636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38730885288440184525636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2149348968357361605773 : Int) * 38730885288440184525636 = (2149348968357361605773 : Int) * 38730885288440184525636 := rfl
  have hBridge38 : ((q11EdgeS004G025082P06AtanReduced - ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P06AtanReduced * ((q11EdgeS004G025082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P06AtanDown_exact : rdn q11EdgeS004G025082P06AtanRatio = q11EdgeS004G025082P06AtanDown := by
  have hBridge1 : q11EdgeS004G025082P06AtanRatio = N3.frac (2149348968357361605773) (38730885288440184525636) := rfl
  have hInt2 : 0 < (38730885288440184525636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61016787126 : Int) * 38730885288440184525636 ≤ (2149348968357361605773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10989128251225326988712 rfl
  have hInt4 : (2149348968357361605773 : Int) * 1099511627776 < ((61016787126 : Int)+1) * 38730885288440184525636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27741757037214857536923 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P06AtanRatio) = N3.frac (61016787126) 1099511627776 := root129_rdn_cert (61016787126 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61016787126 : Int) * 549755813888 = (30508393563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P06AtanRatio) = q11EdgeS004G025082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P06AtanUp_exact : rup q11EdgeS004G025082P06AtanRatio = q11EdgeS004G025082P06AtanUp := by
  have hBridge1 : q11EdgeS004G025082P06AtanRatio = N3.frac (2149348968357361605773) (38730885288440184525636) := rfl
  have hInt2 : 0 < (38730885288440184525636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61016787127 : Int)-1) * 38730885288440184525636 < (2149348968357361605773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10989128251225326988711 rfl
  have hInt4 : (2149348968357361605773 : Int) * 1099511627776 ≤ (61016787127 : Int) * 38730885288440184525636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27741757037214857536924 rfl
  have hBridge5 : (rup q11EdgeS004G025082P06AtanRatio) = N3.frac (61016787127) 1099511627776 := root129_rup_cert (61016787127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P06AtanUp = N3.frac (61016787127) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61016787127 : Int) * 1099511627776 = (61016787127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P06AtanRatio) = q11EdgeS004G025082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P06AtanH0 : Rat := ((969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G025082P06AtanH1 : Rat := ((3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G025082P06AtanH2 : Rat := ((2121072980375302221854520496870720895725918333265361853493687123018287493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G025082P06AtanH3 : Rat := ((1002381714399706763863555589000920731834088843415 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G025082P06AtanH4 : Rat := ((3316169145240076131927263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G025082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P06AtanP1 : Rat := ((930762077794899834969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G025082P06AtanP2 : Rat := ((866318045461079172437273088859743435230961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G025082P06AtanP3 : Rat := ((806335984024570544566835926086331833301679164118769039299275209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G025082P06AtanP4 : Rat := ((750506955891504439724746618199609035711614122720885331650083393777869632035412983521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G025082P06AtanP5 : Rat := ((698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G025082P06AtanP6 : Rat := ((650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G025082P06AtanH6_exact : hsum (-q11EdgeS004G025082P06AtanDown ^ 2) 6 0 = q11EdgeS004G025082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge8 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (-930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P06AtanH5_exact : hsum (-q11EdgeS004G025082P06AtanDown ^ 2) 5 1 = q11EdgeS004G025082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge8 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (-930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-930762077794899834969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH6)) = q11EdgeS004G025082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P06AtanDown ^ 2) 5 0 q11EdgeS004G025082P06AtanH6 q11EdgeS004G025082P06AtanH5 q11EdgeS004G025082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53e7cf5c2b7e6aa7 : q11EdgeS004G025082P06AtanH4 = N3.frac (3316169145240076131927263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanH4_exact : hsum (-q11EdgeS004G025082P06AtanDown ^ 2) 4 2 = q11EdgeS004G025082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge8 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (-930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P06AtanH4 = N3.frac (3316169145240076131927263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53e7cf5c2b7e6aa7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-930762077794899834969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-930762077794899834969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH5) = N3.frac (-930762077794899834969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-930762077794899834969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316169145240076131927263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH5)) = N3.frac (3316169145240076131927263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316169145240076131927263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316169145240076131927263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH5)) = q11EdgeS004G025082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P06AtanDown ^ 2) 4 1 q11EdgeS004G025082P06AtanH5 q11EdgeS004G025082P06AtanH4 q11EdgeS004G025082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_334c61590e50376e : q11EdgeS004G025082P06AtanH3 = N3.frac (1002381714399706763863555589000920731834088843415) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanH3_exact : hsum (-q11EdgeS004G025082P06AtanDown ^ 2) 3 3 = q11EdgeS004G025082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge8 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (-930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P06AtanH3 = N3.frac (1002381714399706763863555589000920731834088843415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_334c61590e50376e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P06AtanH4 = N3.frac (3316169145240076131927263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53e7cf5c2b7e6aa7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-930762077794899834969 : Int) * (3316169145240076131927263 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-342951609326998914496819070217692025623539983 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH4) = N3.frac (-342951609326998914496819070217692025623539983) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-342951609326998914496819070217692025623539983 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002381714399706763863555589000920731834088843415 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH4)) = N3.frac (1002381714399706763863555589000920731834088843415) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002381714399706763863555589000920731834088843415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002381714399706763863555589000920731834088843415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH4)) = q11EdgeS004G025082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P06AtanDown ^ 2) 3 2 q11EdgeS004G025082P06AtanH4 q11EdgeS004G025082P06AtanH3 q11EdgeS004G025082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35683a59b2286344 : q11EdgeS004G025082P06AtanH2 = N3.frac (2121072980375302221854520496870720895725918333265361853493687123018287493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanH2_exact : hsum (-q11EdgeS004G025082P06AtanDown ^ 2) 2 4 = q11EdgeS004G025082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge8 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (-930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P06AtanH2 = N3.frac (2121072980375302221854520496870720895725918333265361853493687123018287493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35683a59b2286344
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P06AtanH3 = N3.frac (1002381714399706763863555589000920731834088843415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_334c61590e50376e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-930762077794899834969 : Int) * (1002381714399706763863555589000920731834088843415 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-932978887238284935076861742120588725804646032623441099274067582379135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH3) = N3.frac (-932978887238284935076861742120588725804646032623441099274067582379135) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-932978887238284935076861742120588725804646032623441099274067582379135 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121072980375302221854520496870720895725918333265361853493687123018287493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH3)) = N3.frac (2121072980375302221854520496870720895725918333265361853493687123018287493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121072980375302221854520496870720895725918333265361853493687123018287493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121072980375302221854520496870720895725918333265361853493687123018287493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH3)) = q11EdgeS004G025082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P06AtanDown ^ 2) 2 3 q11EdgeS004G025082P06AtanH3 q11EdgeS004G025082P06AtanH2 q11EdgeS004G025082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42200985ebd3890e : q11EdgeS004G025082P06AtanH1 = N3.frac (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanH1_exact : hsum (-q11EdgeS004G025082P06AtanDown ^ 2) 1 5 = q11EdgeS004G025082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge8 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (-930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P06AtanH1 = N3.frac (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_42200985ebd3890e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P06AtanH2 = N3.frac (2121072980375302221854520496870720895725918333265361853493687123018287493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_35683a59b2286344
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-930762077794899834969 : Int) * (2121072980375302221854520496870720895725918333265361853493687123018287493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1974214294368737097573561001342121549482320091543038731482961613234855626138360090354696742717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH2) = N3.frac (-1974214294368737097573561001342121549482320091543038731482961613234855626138360090354696742717) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1974214294368737097573561001342121549482320091543038731482961613234855626138360090354696742717 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH2)) = N3.frac (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH2)) = q11EdgeS004G025082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P06AtanDown ^ 2) 1 4 q11EdgeS004G025082P06AtanH2 q11EdgeS004G025082P06AtanH1 q11EdgeS004G025082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a84f519939c4ea2 : q11EdgeS004G025082P06AtanH0 = N3.frac (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanH0_exact : hsum (-q11EdgeS004G025082P06AtanDown ^ 2) 0 6 = q11EdgeS004G025082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge8 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (-930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P06AtanH0 = N3.frac (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a84f519939c4ea2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P06AtanH1 = N3.frac (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_42200985ebd3890e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-930762077794899834969 : Int) * (3206401610357324967309167429790026620203276637800805713608719158174180567596376371911906235828809 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-994799008367032203218003745242159120282191326775585359630944085938231656380388970044538878708153105047605089678607307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH1) = N3.frac (-994799008367032203218003745242159120282191326775585359630944085938231656380388970044538878708153105047605089678607307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-994799008367032203218003745242159120282191326775585359630944085938231656380388970044538878708153105047605089678607307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH1)) = N3.frac (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P06AtanDown ^ 2)) * q11EdgeS004G025082P06AtanH1)) = q11EdgeS004G025082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P06AtanDown ^ 2) 0 5 q11EdgeS004G025082P06AtanH1 q11EdgeS004G025082P06AtanH0 q11EdgeS004G025082P06AtanH1_exact hBridge33
theorem q11EdgeS004G025082P06AtanP0_exact : (q11EdgeS004G025082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e58afda2ea005bc : q11EdgeS004G025082P06AtanP1 = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanP1_exact : (q11EdgeS004G025082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P06AtanP1 = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e58afda2ea005bc
  have hBridge2 : q11EdgeS004G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge10 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (930762077794899834969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06AtanP0 * (q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (930762077794899834969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (930762077794899834969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P06AtanP0 * (q11EdgeS004G025082P06AtanDown ^ 2)) = q11EdgeS004G025082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06AtanDown ^ 2) 0 q11EdgeS004G025082P06AtanP0 q11EdgeS004G025082P06AtanP1 q11EdgeS004G025082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d212243cd2f95ff2 : q11EdgeS004G025082P06AtanP2 = N3.frac (866318045461079172437273088859743435230961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanP2_exact : (q11EdgeS004G025082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P06AtanP2 = N3.frac (866318045461079172437273088859743435230961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d212243cd2f95ff2
  have hBridge2 : q11EdgeS004G025082P06AtanP1 = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e58afda2ea005bc
  have hBridge3 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge10 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (930762077794899834969 : Int) * (930762077794899834969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (866318045461079172437273088859743435230961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06AtanP1 * (q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (866318045461079172437273088859743435230961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (866318045461079172437273088859743435230961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (866318045461079172437273088859743435230961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P06AtanP1 * (q11EdgeS004G025082P06AtanDown ^ 2)) = q11EdgeS004G025082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06AtanDown ^ 2) 1 q11EdgeS004G025082P06AtanP1 q11EdgeS004G025082P06AtanP2 q11EdgeS004G025082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_85bc9a80d6374fa9 : q11EdgeS004G025082P06AtanP3 = N3.frac (806335984024570544566835926086331833301679164118769039299275209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanP3_exact : (q11EdgeS004G025082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P06AtanP3 = N3.frac (806335984024570544566835926086331833301679164118769039299275209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85bc9a80d6374fa9
  have hBridge2 : q11EdgeS004G025082P06AtanP2 = N3.frac (866318045461079172437273088859743435230961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d212243cd2f95ff2
  have hBridge3 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge10 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (866318045461079172437273088859743435230961 : Int) * (930762077794899834969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (806335984024570544566835926086331833301679164118769039299275209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06AtanP2 * (q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (806335984024570544566835926086331833301679164118769039299275209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (806335984024570544566835926086331833301679164118769039299275209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (806335984024570544566835926086331833301679164118769039299275209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P06AtanP2 * (q11EdgeS004G025082P06AtanDown ^ 2)) = q11EdgeS004G025082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06AtanDown ^ 2) 2 q11EdgeS004G025082P06AtanP2 q11EdgeS004G025082P06AtanP3 q11EdgeS004G025082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3e11a3bf27982ed : q11EdgeS004G025082P06AtanP4 = N3.frac (750506955891504439724746618199609035711614122720885331650083393777869632035412983521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanP4_exact : (q11EdgeS004G025082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P06AtanP4 = N3.frac (750506955891504439724746618199609035711614122720885331650083393777869632035412983521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3e11a3bf27982ed
  have hBridge2 : q11EdgeS004G025082P06AtanP3 = N3.frac (806335984024570544566835926086331833301679164118769039299275209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85bc9a80d6374fa9
  have hBridge3 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge10 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (806335984024570544566835926086331833301679164118769039299275209 : Int) * (930762077794899834969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (750506955891504439724746618199609035711614122720885331650083393777869632035412983521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06AtanP3 * (q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (750506955891504439724746618199609035711614122720885331650083393777869632035412983521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (750506955891504439724746618199609035711614122720885331650083393777869632035412983521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (750506955891504439724746618199609035711614122720885331650083393777869632035412983521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P06AtanP3 * (q11EdgeS004G025082P06AtanDown ^ 2)) = q11EdgeS004G025082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06AtanDown ^ 2) 3 q11EdgeS004G025082P06AtanP3 q11EdgeS004G025082P06AtanP4 q11EdgeS004G025082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7771498eaa7b60e4 : q11EdgeS004G025082P06AtanP5 = N3.frac (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanP5_exact : (q11EdgeS004G025082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P06AtanP5 = N3.frac (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7771498eaa7b60e4
  have hBridge2 : q11EdgeS004G025082P06AtanP4 = N3.frac (750506955891504439724746618199609035711614122720885331650083393777869632035412983521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3e11a3bf27982ed
  have hBridge3 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge10 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (750506955891504439724746618199609035711614122720885331650083393777869632035412983521 : Int) * (930762077794899834969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06AtanP4 * (q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P06AtanP4 * (q11EdgeS004G025082P06AtanDown ^ 2)) = q11EdgeS004G025082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06AtanDown ^ 2) 4 q11EdgeS004G025082P06AtanP4 q11EdgeS004G025082P06AtanP5 q11EdgeS004G025082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a576963c4003c300 : q11EdgeS004G025082P06AtanP6 = N3.frac (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanP6_exact : (q11EdgeS004G025082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P06AtanP6 = N3.frac (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a576963c4003c300
  have hBridge2 : q11EdgeS004G025082P06AtanP5 = N3.frac (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7771498eaa7b60e4
  have hBridge3 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30508393563 : Int) * (30508393563 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (930762077794899834969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P06AtanDown ^ 2) = (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanDown) := pow_two q11EdgeS004G025082P06AtanDown
  have hBridge10 : (q11EdgeS004G025082P06AtanDown ^ 2) = N3.frac (930762077794899834969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (698543413665101914354169912060526001259119208273707416192906920194122937517622738044119269281602816545849 : Int) * (930762077794899834969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P06AtanP5 * (q11EdgeS004G025082P06AtanDown ^ 2)) = N3.frac (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P06AtanP5 * (q11EdgeS004G025082P06AtanDown ^ 2)) = q11EdgeS004G025082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P06AtanDown ^ 2) 5 q11EdgeS004G025082P06AtanP5 q11EdgeS004G025082P06AtanP6 q11EdgeS004G025082P06AtanP5_exact hBridge19
def q11EdgeS004G025082P06AtanSeries : QI := ⟨((116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933 : Rat) / (5005 * 2 ^ 507)), ((116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G025082P06AtanShifted : QI := ⟨((139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853 : Rat) / (477313995361328125 * 2 ^ 507)), ((139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G025082P06AtanPositive : QI := ⟨((174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853 : Rat) / (477313995361328125 * 2 ^ 507)), ((174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G025082P06AtanValue : QI := ⟨((958617608407 : Rat) / 1099511627776), ((958617608409 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_befe03342ec2e089 : q11EdgeS004G025082P06AtanSeries.lo = N3.frac (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c45573c47e6f35c : q11EdgeS004G025082P06AtanSeries.hi = N3.frac (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanSeries_exact : atser q11EdgeS004G025082P06AtanRatio = q11EdgeS004G025082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P06AtanRatio q11EdgeS004G025082P06AtanDown q11EdgeS004G025082P06AtanUp q11EdgeS004G025082P06AtanH0 q11EdgeS004G025082P06AtanP6 q11EdgeS004G025082P06AtanSeries
    q11EdgeS004G025082P06AtanDown_exact q11EdgeS004G025082P06AtanUp_exact q11EdgeS004G025082P06AtanH0_exact q11EdgeS004G025082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P06AtanDown = N3.frac (30508393563) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P06AtanUp = N3.frac (61016787127) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P06AtanH0 = N3.frac (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7a84f519939c4ea2
  have hBridge7 : q11EdgeS004G025082P06AtanP6 = N3.frac (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a576963c4003c300
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30508393563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30508393563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30508393563 : Int) * (969870633670792935587337544322296485036882584297493020538615005394676352793310880495202981641656168284427708591481338933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (29589194997224750257178602361510577281476754452368440944837708823518154316027762735957712897494710217147879057931189077338158488279 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanH0) = N3.frac (29589194997224750257178602361510577281476754452368440944837708823518154316027762735957712897494710217147879057931189077338158488279) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30508393563 : Int) * (650177719132872484462034712115058165958339770623638844049081442221088217647930140240827181712739260410163331028473952721993681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19835877741199348846661357328973598665693998784261119805423757127920604202145254890796939260360365767394807708127732908936838345947075403 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanP6) = N3.frac (19835877741199348846661357328973598665693998784261119805423757127920604202145254890796939260360365767394807708127732908936838345947075403) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19835877741199348846661357328973598665693998784261119805423757127920604202145254890796939260360365767394807708127732908936838345947075403 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19835877741199348846661357328973598665693998784261119805423757127920604202145254890796939260360365767394807708127732908936838345947075403 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanP6) / (13 : Rat)) = N3.frac (19835877741199348846661357328973598665693998784261119805423757127920604202145254890796939260360365767394807708127732908936838345947075403) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29589194997224750257178602361510577281476754452368440944837708823518154316027762735957712897494710217147879057931189077338158488279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19835877741199348846661357328973598665693998784261119805423757127920604202145254890796939260360365767394807708127732908936838345947075403 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanH0) - ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanP6) / (13 : Rat))) = N3.frac (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29589194997224750257178602361510577281476754452368440944837708823518154316027762735957712897494710217147879057931189077338158488279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19835877741199348846661357328973598665693998784261119805423757127920604202145254890796939260360365767394807708127732908936838345947075403 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (116256210894710311044369933156713970122446747774720360321559018765270190629199163588544697440998657952047391112981261426618340280390585867744689235159991243 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanH0) + ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanP6) / (13 : Rat))) = N3.frac (116256210894710311044369933156713970122446747774720360321559018765270190629199163588544697440998657952047391112981261426618340280390585867744689235159991243) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61016787127 : Int) * 549755813888 - (30508393563 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G025082P06AtanUp - q11EdgeS004G025082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((116256210894710311044369933156713970122446747774720360321559018765270190629199163588544697440998657952047391112981261426618340280390585867744689235159991243 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanH0) + ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P06AtanUp - q11EdgeS004G025082P06AtanDown)) = N3.frac (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082P06AtanSeries.lo = N3.frac (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_befe03342ec2e089
  have hBridge52 : q11EdgeS004G025082P06AtanSeries.hi = N3.frac (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c45573c47e6f35c
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanH0) - ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanP6) / (13 : Rat))) = q11EdgeS004G025082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanH0) + ((q11EdgeS004G025082P06AtanDown * q11EdgeS004G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P06AtanUp - q11EdgeS004G025082P06AtanDown)) = q11EdgeS004G025082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5912aceb3a314d7a : q11EdgeS004G025082P06AtanShifted.lo = N3.frac (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a21fcfbee40f1157 : q11EdgeS004G025082P06AtanShifted.hi = N3.frac (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanShifted_exact : atanS q11EdgeS004G025082P06AtanReduced = q11EdgeS004G025082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P06AtanReduced q11EdgeS004G025082P06AtanRatio q11EdgeS004G025082P06AtanIndex q11EdgeS004G025082P06AtanSeries q11EdgeS004G025082P06AtanShifted
    q11EdgeS004G025082P06AtanIndex_exact q11EdgeS004G025082P06AtanRatio_exact q11EdgeS004G025082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P06AtanSeries.lo = N3.frac (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_befe03342ec2e089
  have hBridge9 : q11EdgeS004G025082P06AtanSeries.hi = N3.frac (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c45573c47e6f35c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (116256210894710295770744072433215358193201604465049387737179954884207940452906175089679461789152392038404160635499620532616405022036245986379162855911930933 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G025082P06AtanSeries.lo) = N3.frac (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (116256210896617580513892826359602751144799628311862905939727741984270444606606998739032115278974992430298462562646170336562510220282152898784098154588455883 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G025082P06AtanSeries.hi) = N3.frac (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P06AtanShifted.lo = N3.frac (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5912aceb3a314d7a
  have hBridge21 : q11EdgeS004G025082P06AtanShifted.hi = N3.frac (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a21fcfbee40f1157
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G025082P06AtanSeries.lo) = q11EdgeS004G025082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G025082P06AtanSeries.hi) = q11EdgeS004G025082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_54e64190bc3362a8 : q11EdgeS004G025082P06AtanPositive.lo = N3.frac (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_171a61de2033f8e5 : q11EdgeS004G025082P06AtanPositive.hi = N3.frac (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P06AtanPositive_exact : atanP q11EdgeS004G025082P06AtanMagnitude = q11EdgeS004G025082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P06AtanMagnitude q11EdgeS004G025082P06AtanReduced q11EdgeS004G025082P06AtanShifted q11EdgeS004G025082P06AtanPositive
    q11EdgeS004G025082P06AtanReduced_exact q11EdgeS004G025082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P06AtanMagnitude = N3.frac (5939019769947546131409) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (5939019769947546131409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947417700397546131408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P06AtanShifted.lo = N3.frac (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5912aceb3a314d7a
  have hBridge24 : q11EdgeS004G025082P06AtanShifted.hi = N3.frac (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a21fcfbee40f1157
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (139781936383444223845621195607319092488197019595873260665135778103642965416226767771065564778266617788182965899072984103853467310122406460399294242052834510165769100667867 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P06AtanShifted.hi) = N3.frac (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (139781936383262330998059758106801249501212454462378964465010669703256199632875308322116727436466758636463422434498721766818931974241613175382635436023507025252354680738853 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P06AtanShifted.lo) = N3.frac (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P06AtanPositive.lo = N3.frac (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54e64190bc3362a8
  have hBridge46 : q11EdgeS004G025082P06AtanPositive.hi = N3.frac (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_171a61de2033f8e5
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P06AtanShifted.hi) = q11EdgeS004G025082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P06AtanShifted.lo) = q11EdgeS004G025082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P06AtanValue_exact : atanI q11EdgeS004G025082P06AtanArgument = q11EdgeS004G025082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P06AtanArgument q11EdgeS004G025082P06AtanMagnitude q11EdgeS004G025082P06AtanPositive q11EdgeS004G025082P06AtanValue
    q11EdgeS004G025082P06AtanMagnitude_exact q11EdgeS004G025082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P06AtanArgument = N3.frac (5939019769947546131409) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (5939019769947546131409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5939019769947546131409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P06AtanPositive.lo = N3.frac (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54e64190bc3362a8
  have hBridge10 : q11EdgeS004G025082P06AtanPositive.hi = N3.frac (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_171a61de2033f8e5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (958617608407 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 62308847575382661472150419134934217282146888343307909377935563044687619133568601363854494565469799548311977666237263215685048328274093688455339777934255275377314578300928 rfl
  have hInt13 : (174364289995414512726277792943372618353402275297951698073576547290679641384238478168178765024520482790792142960489910514340830859633074434336813776320306550808147453858853 : Int) * 1099511627776 < ((958617608407 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 137682851552061064839080225794535188929331303068380802430705468416752195942180863323532795621189750092071174849124530673488930785643831021406834057329744724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P06AtanPositive.lo) = N3.frac (958617608407) 1099511627776 := root129_rdn_cert (958617608407 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((958617608409 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62310450450492906768300611708751234767352988420541347397950720372688011099967850754451819201445186121897159703331122441052566940418461670738289747416482920703299642458111 rfl
  have hInt17 : (174364289995596405574839188939527679971942993656093341304759046648124850726633142774434801441699089265948622875997470599577281958090676688799342477919223659270872742964187 : Int) * 1099511627776 ≤ (958617608409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137681248676950819542930033220718171444125202991147364410690311088751803975781613932935470985214363518485992812030671448121412173499463039123884087847517079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS004G025082P06AtanPositive.hi) = N3.frac (958617608409) 1099511627776 := root129_rup_cert (958617608409 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P06AtanValue.lo = N3.frac (958617608407) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G025082P06AtanValue.hi = N3.frac (958617608409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (958617608407 : Int) * 1099511627776 = (958617608407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P06AtanPositive.lo) = q11EdgeS004G025082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (958617608409 : Int) * 1099511627776 = (958617608409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P06AtanPositive.hi) = q11EdgeS004G025082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P06 : EV := ⟨⟨((-2108768517 : Rat) / 1099511627776), ((-2108768513 : Rat) / 1099511627776)⟩, ⟨((145852010849 : Rat) / 549755813888), ((291704021699 : Rat) / 1099511627776)⟩, ⟨((958617608407 : Rat) / 1099511627776), ((958617608409 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G025082P06AtU_exact : edge q11EdgeS004G025082P06U q11EdgeS004G025082Y = q11EdgeS004G025082P06 := by
  refine q11Edge082_exact q11EdgeS004G025082P06U q11EdgeS004G025082Y q11EdgeS004G025082P06LogArgument q11EdgeS004G025082P06AtanArgument q11EdgeS004G025082P06LogValue q11EdgeS004G025082P06AtanValue q11EdgeS004G025082P06
    q11EdgeS004G025082P06LogArgument_exact q11EdgeS004G025082P06AtanArgument_exact q11EdgeS004G025082P06LogValue_exact q11EdgeS004G025082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P06U = N3.frac (5939019769947546131409) (5950252330075164205000) := rfl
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
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (5939019769947546131409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5939019769947546131409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P06LogValue.lo = N3.frac (145852010849) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G025082P06LogValue.hi = N3.frac (291704021699) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (145852010849 : Int) * (549755813888 : Int) = (145852010849 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.lo) = N3.frac (145852010849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (291704021699 : Int) * (1099511627776 : Int) = (291704021699 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.hi) = N3.frac (291704021699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P06AtanValue.lo = N3.frac (958617608407) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G025082P06AtanValue.hi = N3.frac (958617608409) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((145852010849 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-403903803039 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.lo) - (1 : Rat)) = N3.frac (-403903803039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5939019769947546131409 : Int) * (-403903803039 : Int) * (3271185812559440317735019479040000 : Int) = (-2398792671405620764021987147551951 : Int) * 5950252330075164205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2398792671405620764021987147551951) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (958617608407 : Int) * (10222455664248250992921935872 : Int) = (7476621309424144810479453125 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.lo) = N3.frac (7476621309424144810479453125) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2398792671405620764021987147551951 : Int) * 10222455664248250992921935872 + (7476621309424144810479453125 : Int) * 3271185812559440317735019479040000) * (3271185812559440317735019479040000 : Int) = (-6273852389894424668562147551951 : Int) * 3271185812559440317735019479040000 * 10222455664248250992921935872 := rfl
  have hBridge57 : ((q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.lo)) = N3.frac (-6273852389894424668562147551951) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((291704021699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-807807606077 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.hi) - (1 : Rat)) = N3.frac (-807807606077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5939019769947546131409 : Int) * (-807807606077 : Int) * (6542371625118880635470038958080000 : Int) = (-4797585342805302508274026748972493 : Int) * 5950252330075164205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.hi) - (1 : Rat))) = N3.frac (-4797585342805302508274026748972493) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (958617608409 : Int) * (10222455664248250992921935872 : Int) = (7476621309439743566946796875 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.hi) = N3.frac (7476621309439743566946796875) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6542371625118880635470038958080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4797585342805302508274026748972493 : Int) * 10222455664248250992921935872 + (7476621309439743566946796875 : Int) * 6542371625118880635470038958080000) * (6542371625118880635470038958080000 : Int) = (-12547704763866625428076748972493 : Int) * 6542371625118880635470038958080000 * 10222455664248250992921935872 := rfl
  have hBridge77 : ((q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.hi)) = N3.frac (-12547704763866625428076748972493) (6542371625118880635470038958080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3271185812559440317735019479040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-2108768517 : Int) * 3271185812559440317735019479040000 ≤ (-6273852389894424668562147551951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1143244253062309677517355849089024 rfl
  have hInt80 : (-6273852389894424668562147551951 : Int) * 1099511627776 < ((-2108768517 : Int)+1) * 3271185812559440317735019479040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2127941559497130640217663629950975 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.lo))) = N3.frac (-2108768517) 1099511627776 := root129_rdn_cert (-2108768517 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6542371625118880635470038958080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-2108768513 : Int)-1) * 6542371625118880635470038958080000 < (-12547704763866625428076748972493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166043958818790669348556014354431 rfl
  have hInt84 : (-12547704763866625428076748972493 : Int) * 1099511627776 ≤ (-2108768513 : Int) * 6542371625118880635470038958080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6376327666300089966121482943725568 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.hi))) = N3.frac (-2108768513) 1099511627776 := root129_rup_cert (-2108768513 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P06.g.lo = N3.frac (-2108768517) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-2108768517 : Int) * 1099511627776 = (-2108768517 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.lo))) = q11EdgeS004G025082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P06.g.hi = N3.frac (-2108768513) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-2108768513 : Int) * 1099511627776 = (-2108768513 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P06AtanValue.hi))) = q11EdgeS004G025082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P06.l.lo = N3.frac (145852010849) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (145852010849 : Int) * 549755813888 = (145852010849 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.lo) = q11EdgeS004G025082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P06.l.hi = N3.frac (291704021699) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (291704021699 : Int) * 1099511627776 = (291704021699 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P06LogValue.hi) = q11EdgeS004G025082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P06.a.lo = N3.frac (958617608407) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (958617608407 : Int) * 1099511627776 = (958617608407 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G025082P06AtanValue.lo = q11EdgeS004G025082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P06.a.hi = N3.frac (958617608409) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (958617608409 : Int) * 1099511627776 = (958617608409 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G025082P06AtanValue.hi = q11EdgeS004G025082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P06_exact : edge (q11EdgeS004G025082X - pinnedEdge 6) q11EdgeS004G025082Y = q11EdgeS004G025082P06 := by
  rw [q11EdgeS004G025082P06U_exact]
  exact q11EdgeS004G025082P06AtU_exact

end Li2Lean.P0.Q11Data
end
