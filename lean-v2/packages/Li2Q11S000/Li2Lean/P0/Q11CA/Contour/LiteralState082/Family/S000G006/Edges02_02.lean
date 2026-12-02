/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082P02U : Rat := ((9531919196392205957309 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082P02LogArgument : Rat := ((90860742119300412266374752720076669130521481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082P02AtanArgument : Rat := ((9531919196392205957309 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082P02U_exact : q11EdgeS000G006082X - pinnedEdge 2 = q11EdgeS000G006082P02U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (16 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (9531919196392205957309 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 2) = N3.frac (9531919196392205957309) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P02U = N3.frac (9531919196392205957309) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531919196392205957309 : Int) * 5000124275004297205000 = (9531919196392205957309 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 2) = q11EdgeS000G006082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P02LogArgument_exact : q11EdgeS000G006082P02U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P02LogArgument := by
  have hBridge1 : q11EdgeS000G006082P02U = N3.frac (9531919196392205957309) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531919196392205957309 : Int) * (9531919196392205957309 : Int) * (25001242765487248743070321215970812025000000 : Int) = (90857483566550237402672252720076669130521481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082P02U * q11EdgeS000G006082P02U) = N3.frac (90857483566550237402672252720076669130521481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02U ^ 2) = (q11EdgeS000G006082P02U * q11EdgeS000G006082P02U) := pow_two q11EdgeS000G006082P02U
  have hBridge8 : (q11EdgeS000G006082P02U ^ 2) = N3.frac (90857483566550237402672252720076669130521481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90857483566550237402672252720076669130521481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (90860742119300412266374752720076669130521481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P02U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (90860742119300412266374752720076669130521481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P02LogArgument = N3.frac (90860742119300412266374752720076669130521481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90860742119300412266374752720076669130521481 : Int) * 25001242765487248743070321215970812025000000 = (90860742119300412266374752720076669130521481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082P02U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P02AtanArgument_exact : q11EdgeS000G006082P02U / q11EdgeS000G006082Y = q11EdgeS000G006082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P02U = N3.frac (9531919196392205957309) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531919196392205957309 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (9531919196392205957309 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P02U / q11EdgeS000G006082Y) = N3.frac (9531919196392205957309) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P02AtanArgument = N3.frac (9531919196392205957309) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531919196392205957309 : Int) * 57083734550000000000 = (9531919196392205957309 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P02U / q11EdgeS000G006082Y) = q11EdgeS000G006082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P02LogK : Int := 2
def q11EdgeS000G006082P02LogDown : Rat := ((499487382515 : Rat) / 549755813888)
def q11EdgeS000G006082P02LogUp : Rat := ((998974765031 : Rat) / 1099511627776)
def q11EdgeS000G006082P02LogY : Rat := ((-50268431373 : Rat) / 1049243196403)
theorem q11EdgeS000G006082P02LogK_exact : logRed q11EdgeS000G006082P02LogArgument = q11EdgeS000G006082P02LogK := by
  have hBridge1 : q11EdgeS000G006082P02LogArgument = N3.frac (90860742119300412266374752720076669130521481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8979154271820822438498103934415404970563079 : Int) * 90860742119300412266374752720076669130521481 + (32632482648725093809949084208494689686676699 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P02LogArgument.num = (90860742119300412266374752720076669130521481 : Int) ∧ q11EdgeS000G006082P02LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-8979154271820822438498103934415404970563079) (32632482648725093809949084208494689686676699) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90860742119300412266374752720076669130521481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90860742119300412266374752720076669130521481 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90860742119300412266374752720076669130521481 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90860742119300412266374752720076669130521481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (90860742119300412266374752720076669130521481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P02LogArgument / pow2z (2 : Int)) = N3.frac (90860742119300412266374752720076669130521481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100004971061948994972281284863883248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100004971061948994972281284863883248099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90860742119300412266374752720076669130521481 : Int) * 3 ≤ (4 : Int) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127437657889894743090000881295302985008435557 rfl
  have hBridge42 : (q11EdgeS000G006082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100004971061948994972281284863883248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100004971061948994972281284863883248099999999 rfl
  have hInt45 : (2 : Int) * 100004971061948994972281284863883248100000000 ≤ (90860742119300412266374752720076669130521481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72572284234003246854561688432463511191564443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90860742119300412266374752720076669130521481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G006082P02LogDown_exact : rdn (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK) = q11EdgeS000G006082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogArgument = N3.frac (90860742119300412266374752720076669130521481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90860742119300412266374752720076669130521481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (90860742119300412266374752720076669130521481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK) = N3.frac (90860742119300412266374752720076669130521481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100004971061948994972281284863883248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998974765030 : Int) * 100004971061948994972281284863883248100000000 ≤ (90860742119300412266374752720076669130521481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84913451070233763716718847169150235044256256 rfl
  have hInt18 : (90860742119300412266374752720076669130521481 : Int) * 1099511627776 < ((998974765030 : Int)+1) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15091519991715231255562437694733013055743743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK)) = N3.frac (998974765030) 1099511627776 := root129_rdn_cert (998974765030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P02LogDown = N3.frac (499487382515) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998974765030 : Int) * 549755813888 = (499487382515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK)) = q11EdgeS000G006082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P02LogUp_exact : rup (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK) = q11EdgeS000G006082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogArgument = N3.frac (90860742119300412266374752720076669130521481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90860742119300412266374752720076669130521481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (90860742119300412266374752720076669130521481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK) = N3.frac (90860742119300412266374752720076669130521481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100004971061948994972281284863883248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998974765031 : Int)-1) * 100004971061948994972281284863883248100000000 < (90860742119300412266374752720076669130521481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84913451070233763716718847169150235044256255 rfl
  have hInt18 : (90860742119300412266374752720076669130521481 : Int) * 1099511627776 ≤ (998974765031 : Int) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15091519991715231255562437694733013055743744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK)) = N3.frac (998974765031) 1099511627776 := root129_rup_cert (998974765031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P02LogUp = N3.frac (998974765031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998974765031 : Int) * 1099511627776 = (998974765031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P02LogArgument / pow2z q11EdgeS000G006082P02LogK)) = q11EdgeS000G006082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P02LogY_exact : logCoordinate q11EdgeS000G006082P02LogDown = q11EdgeS000G006082P02LogY := by
  have hBridge1 : q11EdgeS000G006082P02LogDown = N3.frac (499487382515) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499487382515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50268431373 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P02LogDown - (1 : Rat)) = N3.frac (-50268431373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499487382515 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049243196403 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P02LogDown + (1 : Rat)) = N3.frac (1049243196403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50268431373 : Int) * 549755813888 * (1049243196403 : Int) = (-50268431373 : Int) * 549755813888 * (1049243196403 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P02LogDown - (1 : Rat)) / (q11EdgeS000G006082P02LogDown + (1 : Rat))) = N3.frac (-50268431373) (1049243196403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P02LogDown = ((q11EdgeS000G006082P02LogDown - (1 : Rat)) / (q11EdgeS000G006082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P02LogDown = N3.frac (-50268431373) (1049243196403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt23 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50268431373 : Int) * 1049243196403 = (-50268431373 : Int) * 1049243196403 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P02LogDown = q11EdgeS000G006082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P02LogH0 : Rat := ((623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268 : Rat) / 622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865)
def q11EdgeS000G006082P02LogH1 : Rat := ((566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521 : Rat) / 1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955)
def q11EdgeS000G006082P02LogH2 : Rat := ((102910670629526623442101041280233405163262371423821266881037111299847244128 : Rat) / 513709621994723628938362032570051529732402241666598832274066834987399492665)
def q11EdgeS000G006082P02LogH3 : Rat := ((13355907714612189180107041758606879987450098966311 : Rat) / 93324435656473391849723870430442967445773044948637)
def q11EdgeS000G006082P02LogH4 : Rat := ((12132766373912146849508660 : Rat) / 108990217234600458781702491)
def q11EdgeS000G006082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P02LogP1 : Rat := ((2526915192702010665129 : Rat) / 1100911285197984432138409)
def q11EdgeS000G006082P02LogP2 : Rat := ((6385300391108239693813808453490860976586641 : Rat) / 1212005657876277816230180135460298278516533051281)
def q11EdgeS000G006082P02LogP3 : Rat := ((16135112568257501573285900185390673014016461623246530344505941689 : Rat) / 1334310706479801633606135149532601375928317510822334629283290480486751929)
def q11EdgeS000G006082P02LogP4 : Rat := ((40772061084687038799473778629865506821446236585149285252711457563688336923987379662881 : Rat) / 1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961)
def q11EdgeS000G006082P02LogP5 : Rat := ((103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649 : Rat) / 1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049)
def q11EdgeS000G006082P02LogP6 : Rat := ((260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721 : Rat) / 1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041)
theorem q11EdgeS000G006082P02LogH6_exact : hsum (q11EdgeS000G006082P02LogY ^ 2) 6 0 = q11EdgeS000G006082P02LogH6 := by
  have hBridge1 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt2 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge6 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge8 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P02LogH5_exact : hsum (q11EdgeS000G006082P02LogY ^ 2) 5 1 = q11EdgeS000G006082P02LogH5 := by
  have hBridge1 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt2 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge6 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge8 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526915192702010665129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100911285197984432138409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH6)) = q11EdgeS000G006082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 5 0 q11EdgeS000G006082P02LogH6 q11EdgeS000G006082P02LogH5 q11EdgeS000G006082P02LogH6_exact hBridge32
theorem q11EdgeS000G006082P02LogH4_exact : hsum (q11EdgeS000G006082P02LogY ^ 2) 4 2 = q11EdgeS000G006082P02LogH4 := by
  have hBridge1 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt2 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge6 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge8 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogH4 = N3.frac (12132766373912146849508660) (108990217234600458781702491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12110024137177828753522499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526915192702010665129 : Int) * (1 : Int) * (12110024137177828753522499 : Int) = (2526915192702010665129 : Int) * 1100911285197984432138409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH5) = N3.frac (2526915192702010665129) (12110024137177828753522499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12110024137177828753522499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108990217234600458781702491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12110024137177828753522499 + (2526915192702010665129 : Int) * 9) * (108990217234600458781702491 : Int) = (12132766373912146849508660 : Int) * 9 * 12110024137177828753522499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH5)) = N3.frac (12132766373912146849508660) (108990217234600458781702491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108990217234600458781702491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108990217234600458781702491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12132766373912146849508660 : Int) * 108990217234600458781702491 = (12132766373912146849508660 : Int) * 108990217234600458781702491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH5)) = q11EdgeS000G006082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 4 1 q11EdgeS000G006082P02LogH5 q11EdgeS000G006082P02LogH4 q11EdgeS000G006082P02LogH5_exact hBridge32
theorem q11EdgeS000G006082P02LogH3_exact : hsum (q11EdgeS000G006082P02LogY ^ 2) 3 3 = q11EdgeS000G006082P02LogH3 := by
  have hBridge1 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt2 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge6 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge8 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogH3 = N3.frac (13355907714612189180107041758606879987450098966311) (93324435656473391849723870430442967445773044948637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P02LogH4 = N3.frac (12132766373912146849508660) (108990217234600458781702491) := rfl
  have hInt19 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108990217234600458781702491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13332062236639055978531981490063281063681863564091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526915192702010665129 : Int) * (12132766373912146849508660 : Int) * (13332062236639055978531981490063281063681863564091 : Int) = (3406496853304743082151466934799846252605057460 : Int) * 1100911285197984432138409 * 108990217234600458781702491 := rfl
  have hBridge23 : ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH4) = N3.frac (3406496853304743082151466934799846252605057460) (13332062236639055978531981490063281063681863564091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13332062236639055978531981490063281063681863564091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93324435656473391849723870430442967445773044948637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13332062236639055978531981490063281063681863564091 + (3406496853304743082151466934799846252605057460 : Int) * 7) * (93324435656473391849723870430442967445773044948637 : Int) = (13355907714612189180107041758606879987450098966311 : Int) * 7 * 13332062236639055978531981490063281063681863564091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH4)) = N3.frac (13355907714612189180107041758606879987450098966311) (93324435656473391849723870430442967445773044948637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93324435656473391849723870430442967445773044948637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93324435656473391849723870430442967445773044948637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13355907714612189180107041758606879987450098966311 : Int) * 93324435656473391849723870430442967445773044948637 = (13355907714612189180107041758606879987450098966311 : Int) * 93324435656473391849723870430442967445773044948637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH4)) = q11EdgeS000G006082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 3 2 q11EdgeS000G006082P02LogH4 q11EdgeS000G006082P02LogH3 q11EdgeS000G006082P02LogH4_exact hBridge32
theorem q11EdgeS000G006082P02LogH2_exact : hsum (q11EdgeS000G006082P02LogY ^ 2) 2 4 = q11EdgeS000G006082P02LogH2 := by
  have hBridge1 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt2 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge6 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge8 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogH2 = N3.frac (102910670629526623442101041280233405163262371423821266881037111299847244128) (513709621994723628938362032570051529732402241666598832274066834987399492665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P02LogH3 = N3.frac (13355907714612189180107041758606879987450098966311) (93324435656473391849723870430442967445773044948637) := rfl
  have hInt19 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93324435656473391849723870430442967445773044948637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102741924398944725787672406514010305946480448333319766454813366997479898533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526915192702010665129 : Int) * (13355907714612189180107041758606879987450098966311 : Int) * (102741924398944725787672406514010305946480448333319766454813366997479898533 : Int) = (33749246116379530885726953244619843356384618100300085244748860473469119 : Int) * 1100911285197984432138409 * 93324435656473391849723870430442967445773044948637 := rfl
  have hBridge23 : ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH3) = N3.frac (33749246116379530885726953244619843356384618100300085244748860473469119) (102741924398944725787672406514010305946480448333319766454813366997479898533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102741924398944725787672406514010305946480448333319766454813366997479898533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (513709621994723628938362032570051529732402241666598832274066834987399492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102741924398944725787672406514010305946480448333319766454813366997479898533 + (33749246116379530885726953244619843356384618100300085244748860473469119 : Int) * 5) * (513709621994723628938362032570051529732402241666598832274066834987399492665 : Int) = (102910670629526623442101041280233405163262371423821266881037111299847244128 : Int) * 5 * 102741924398944725787672406514010305946480448333319766454813366997479898533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH3)) = N3.frac (102910670629526623442101041280233405163262371423821266881037111299847244128) (513709621994723628938362032570051529732402241666598832274066834987399492665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (513709621994723628938362032570051529732402241666598832274066834987399492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (513709621994723628938362032570051529732402241666598832274066834987399492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102910670629526623442101041280233405163262371423821266881037111299847244128 : Int) * 513709621994723628938362032570051529732402241666598832274066834987399492665 = (102910670629526623442101041280233405163262371423821266881037111299847244128 : Int) * 513709621994723628938362032570051529732402241666598832274066834987399492665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH3)) = q11EdgeS000G006082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 2 3 q11EdgeS000G006082P02LogH3 q11EdgeS000G006082P02LogH2 q11EdgeS000G006082P02LogH3_exact hBridge32
theorem q11EdgeS000G006082P02LogH1_exact : hsum (q11EdgeS000G006082P02LogY ^ 2) 1 5 = q11EdgeS000G006082P02LogH1 := by
  have hBridge1 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt2 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge6 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge8 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogH1 = N3.frac (566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521) (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P02LogH2 = N3.frac (102910670629526623442101041280233405163262371423821266881037111299847244128) (513709621994723628938362032570051529732402241666598832274066834987399492665) := rfl
  have hInt19 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513709621994723628938362032570051529732402241666598832274066834987399492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565548720168781961349057430814915354900391560900844894008962756528337602709412556801139167660269985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526915192702010665129 : Int) * (102910670629526623442101041280233405163262371423821266881037111299847244128 : Int) * (565548720168781961349057430814915354900391560900844894008962756528337602709412556801139167660269985 : Int) = (260046537104903416881813883679043796223299065071826990173153743577351150287314558182394919612512 : Int) * 1100911285197984432138409 * 513709621994723628938362032570051529732402241666598832274066834987399492665 := rfl
  have hBridge23 : ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH2) = N3.frac (260046537104903416881813883679043796223299065071826990173153743577351150287314558182394919612512) (565548720168781961349057430814915354900391560900844894008962756528337602709412556801139167660269985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565548720168781961349057430814915354900391560900844894008962756528337602709412556801139167660269985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565548720168781961349057430814915354900391560900844894008962756528337602709412556801139167660269985 + (260046537104903416881813883679043796223299065071826990173153743577351150287314558182394919612512 : Int) * 3) * (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 : Int) = (566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521 : Int) * 3 * 565548720168781961349057430814915354900391560900844894008962756528337602709412556801139167660269985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH2)) = N3.frac (566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521) (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521 : Int) * 1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 = (566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521 : Int) * 1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH2)) = q11EdgeS000G006082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 1 4 q11EdgeS000G006082P02LogH2 q11EdgeS000G006082P02LogH1 q11EdgeS000G006082P02LogH2_exact hBridge32
theorem q11EdgeS000G006082P02LogH0_exact : hsum (q11EdgeS000G006082P02LogY ^ 2) 0 6 = q11EdgeS000G006082P02LogH0 := by
  have hBridge1 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt2 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge6 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge8 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P02LogH0 = N3.frac (623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268) (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P02LogH1 = N3.frac (566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521) (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955) := rfl
  have hInt19 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2526915192702010665129 : Int) * (566328859780096671599702872465952486289061458096060374979482217759069656160274500475686352419107521 : Int) * (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) = (477021666614644319409965990741960112764198755730300548013348070054377590451562175778512901620354516350294866995258778403 : Int) * 1100911285197984432138409 * 1696646160506345884047172292444746064701174682702534682026888269585012808128237670403417502980809955 := rfl
  have hBridge23 : ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH1) = N3.frac (477021666614644319409965990741960112764198755730300548013348070054377590451562175778512901620354516350294866995258778403) (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 + (477021666614644319409965990741960112764198755730300548013348070054377590451562175778512901620354516350294866995258778403 : Int) * 1) * (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) = (623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268 : Int) * 1 * 622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH1)) = N3.frac (623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268) (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268 : Int) * 622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 = (623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268 : Int) * 622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P02LogY ^ 2) * q11EdgeS000G006082P02LogH1)) = q11EdgeS000G006082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 0 5 q11EdgeS000G006082P02LogH1 q11EdgeS000G006082P02LogH0 q11EdgeS000G006082P02LogH1_exact hBridge32
theorem q11EdgeS000G006082P02LogP0_exact : (q11EdgeS000G006082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P02LogP0 := by
  have hBridge1 : q11EdgeS000G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P02LogP1_exact : (q11EdgeS000G006082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P02LogP1 := by
  have hBridge1 : q11EdgeS000G006082P02LogP1 = N3.frac (2526915192702010665129) (1100911285197984432138409) := rfl
  have hBridge2 : q11EdgeS000G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt4 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge8 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge10 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2526915192702010665129 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1 * 1100911285197984432138409 := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogP0 * (q11EdgeS000G006082P02LogY ^ 2)) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2526915192702010665129 : Int) * 1100911285197984432138409 = (2526915192702010665129 : Int) * 1100911285197984432138409 := rfl
  have hBridge19 : (q11EdgeS000G006082P02LogP0 * (q11EdgeS000G006082P02LogY ^ 2)) = q11EdgeS000G006082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 0 q11EdgeS000G006082P02LogP0 q11EdgeS000G006082P02LogP1 q11EdgeS000G006082P02LogP0_exact hBridge19
theorem q11EdgeS000G006082P02LogP2_exact : (q11EdgeS000G006082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P02LogP2 := by
  have hBridge1 : q11EdgeS000G006082P02LogP2 = N3.frac (6385300391108239693813808453490860976586641) (1212005657876277816230180135460298278516533051281) := rfl
  have hBridge2 : q11EdgeS000G006082P02LogP1 = N3.frac (2526915192702010665129) (1100911285197984432138409) := rfl
  have hBridge3 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt4 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge8 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge10 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge9.trans hBridge8
  have hInt11 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1212005657876277816230180135460298278516533051281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2526915192702010665129 : Int) * (2526915192702010665129 : Int) * (1212005657876277816230180135460298278516533051281 : Int) = (6385300391108239693813808453490860976586641 : Int) * 1100911285197984432138409 * 1100911285197984432138409 := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogP1 * (q11EdgeS000G006082P02LogY ^ 2)) = N3.frac (6385300391108239693813808453490860976586641) (1212005657876277816230180135460298278516533051281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1212005657876277816230180135460298278516533051281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1212005657876277816230180135460298278516533051281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6385300391108239693813808453490860976586641 : Int) * 1212005657876277816230180135460298278516533051281 = (6385300391108239693813808453490860976586641 : Int) * 1212005657876277816230180135460298278516533051281 := rfl
  have hBridge19 : (q11EdgeS000G006082P02LogP1 * (q11EdgeS000G006082P02LogY ^ 2)) = q11EdgeS000G006082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 1 q11EdgeS000G006082P02LogP1 q11EdgeS000G006082P02LogP2 q11EdgeS000G006082P02LogP1_exact hBridge19
theorem q11EdgeS000G006082P02LogP3_exact : (q11EdgeS000G006082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P02LogP3 := by
  have hBridge1 : q11EdgeS000G006082P02LogP3 = N3.frac (16135112568257501573285900185390673014016461623246530344505941689) (1334310706479801633606135149532601375928317510822334629283290480486751929) := rfl
  have hBridge2 : q11EdgeS000G006082P02LogP2 = N3.frac (6385300391108239693813808453490860976586641) (1212005657876277816230180135460298278516533051281) := rfl
  have hBridge3 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt4 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge8 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge10 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge9.trans hBridge8
  have hInt11 : (1212005657876277816230180135460298278516533051281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1334310706479801633606135149532601375928317510822334629283290480486751929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6385300391108239693813808453490860976586641 : Int) * (2526915192702010665129 : Int) * (1334310706479801633606135149532601375928317510822334629283290480486751929 : Int) = (16135112568257501573285900185390673014016461623246530344505941689 : Int) * 1212005657876277816230180135460298278516533051281 * 1100911285197984432138409 := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogP2 * (q11EdgeS000G006082P02LogY ^ 2)) = N3.frac (16135112568257501573285900185390673014016461623246530344505941689) (1334310706479801633606135149532601375928317510822334629283290480486751929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334310706479801633606135149532601375928317510822334629283290480486751929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1334310706479801633606135149532601375928317510822334629283290480486751929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16135112568257501573285900185390673014016461623246530344505941689 : Int) * 1334310706479801633606135149532601375928317510822334629283290480486751929 = (16135112568257501573285900185390673014016461623246530344505941689 : Int) * 1334310706479801633606135149532601375928317510822334629283290480486751929 := rfl
  have hBridge19 : (q11EdgeS000G006082P02LogP2 * (q11EdgeS000G006082P02LogY ^ 2)) = q11EdgeS000G006082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 2 q11EdgeS000G006082P02LogP2 q11EdgeS000G006082P02LogP3 q11EdgeS000G006082P02LogP2_exact hBridge19
theorem q11EdgeS000G006082P02LogP4_exact : (q11EdgeS000G006082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P02LogP4 := by
  have hBridge1 : q11EdgeS000G006082P02LogP4 = N3.frac (40772061084687038799473778629865506821446236585149285252711457563688336923987379662881) (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961) := rfl
  have hBridge2 : q11EdgeS000G006082P02LogP3 = N3.frac (16135112568257501573285900185390673014016461623246530344505941689) (1334310706479801633606135149532601375928317510822334629283290480486751929) := rfl
  have hBridge3 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt4 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge8 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge10 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge9.trans hBridge8
  have hInt11 : (1334310706479801633606135149532601375928317510822334629283290480486751929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16135112568257501573285900185390673014016461623246530344505941689 : Int) * (2526915192702010665129 : Int) * (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 : Int) = (40772061084687038799473778629865506821446236585149285252711457563688336923987379662881 : Int) * 1334310706479801633606135149532601375928317510822334629283290480486751929 * 1100911285197984432138409 := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogP3 * (q11EdgeS000G006082P02LogY ^ 2)) = N3.frac (40772061084687038799473778629865506821446236585149285252711457563688336923987379662881) (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40772061084687038799473778629865506821446236585149285252711457563688336923987379662881 : Int) * 1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 = (40772061084687038799473778629865506821446236585149285252711457563688336923987379662881 : Int) * 1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 := rfl
  have hBridge19 : (q11EdgeS000G006082P02LogP3 * (q11EdgeS000G006082P02LogY ^ 2)) = q11EdgeS000G006082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 3 q11EdgeS000G006082P02LogP3 q11EdgeS000G006082P02LogP4 q11EdgeS000G006082P02LogP3_exact hBridge19
theorem q11EdgeS000G006082P02LogP5_exact : (q11EdgeS000G006082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P02LogP5 := by
  have hBridge1 : q11EdgeS000G006082P02LogP5 = N3.frac (103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649) (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049) := rfl
  have hBridge2 : q11EdgeS000G006082P02LogP4 = N3.frac (40772061084687038799473778629865506821446236585149285252711457563688336923987379662881) (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961) := rfl
  have hBridge3 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt4 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge8 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge10 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge9.trans hBridge8
  have hInt11 : (1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40772061084687038799473778629865506821446236585149285252711457563688336923987379662881 : Int) * (2526915192702010665129 : Int) * (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 : Int) = (103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649 : Int) * 1468957714724108990517032287830948973767250807534662062360942224748928838206266381301660175740961 * 1100911285197984432138409 := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogP4 * (q11EdgeS000G006082P02LogY ^ 2)) = N3.frac (103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649) (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649 : Int) * 1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 = (103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649 : Int) * 1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 := rfl
  have hBridge19 : (q11EdgeS000G006082P02LogP4 * (q11EdgeS000G006082P02LogY ^ 2)) = q11EdgeS000G006082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 4 q11EdgeS000G006082P02LogP4 q11EdgeS000G006082P02LogP5 q11EdgeS000G006082P02LogP4_exact hBridge19
theorem q11EdgeS000G006082P02LogP6_exact : (q11EdgeS000G006082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P02LogP6 := by
  have hBridge1 : q11EdgeS000G006082P02LogP6 = N3.frac (260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721) (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041) := rfl
  have hBridge2 : q11EdgeS000G006082P02LogP5 = N3.frac (103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649) (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049) := rfl
  have hBridge3 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hInt4 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge8 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge10 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge9.trans hBridge8
  have hInt11 : (1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103027540592670098628625098129876111095038917385778089679872684694162287301442166168874067700092938602376649 : Int) * (2526915192702010665129 : Int) * (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 : Int) = (260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721 : Int) * 1617192125618413008215146553913317122579878243958958360955977844207646816384266487917072716618302935765560825983282671049 * 1100911285197984432138409 := rfl
  have hBridge15 : (q11EdgeS000G006082P02LogP5 * (q11EdgeS000G006082P02LogY ^ 2)) = N3.frac (260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721) (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721 : Int) * 1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 = (260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721 : Int) * 1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 := rfl
  have hBridge19 : (q11EdgeS000G006082P02LogP5 * (q11EdgeS000G006082P02LogY ^ 2)) = q11EdgeS000G006082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02LogY ^ 2) 5 q11EdgeS000G006082P02LogP5 q11EdgeS000G006082P02LogP6 q11EdgeS000G006082P02LogP5_exact hBridge19
def q11EdgeS000G006082P02LogPositive : QI := ⟨((177351568301 : Rat) / 137438953472), ((709406273205 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082P02LogPositive_exact : logPos q11EdgeS000G006082P02LogArgument q11EdgeS000G006082P02LogK = q11EdgeS000G006082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P02LogArgument q11EdgeS000G006082P02LogK q11EdgeS000G006082P02LogDown q11EdgeS000G006082P02LogUp q11EdgeS000G006082P02LogY q11EdgeS000G006082P02LogH0 q11EdgeS000G006082P02LogP6 q11EdgeS000G006082P02LogPositive
    q11EdgeS000G006082P02LogDown_exact q11EdgeS000G006082P02LogUp_exact q11EdgeS000G006082P02LogY_exact q11EdgeS000G006082P02LogH0_exact q11EdgeS000G006082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P02LogDown = N3.frac (499487382515) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082P02LogUp = N3.frac (998974765031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082P02LogY = N3.frac (-50268431373) (1049243196403) := rfl
  have hBridge7 : q11EdgeS000G006082P02LogH0 = N3.frac (623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268) (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865) := rfl
  have hBridge8 : q11EdgeS000G006082P02LogP6 = N3.frac (260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721) (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499487382515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499487382514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049243196403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049243196402 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50268431373 : Int) * 1 < (0 : Int) * 1049243196403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50268431372 rfl
  have hBridge16 : q11EdgeS000G006082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082P02LogY) = N3.frac (50268431373) (1049243196403) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50268431373) (1049243196403))
  have hInt18 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50268431373 : Int) * (623095990029703652482241389247369052306017322679929269516064818089998401898394160023851508799666984786091212870559087132268 : Int) * (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 : Int) = (-31322058013599650286330992376601551326649079180085220929162325229176813603509099752062959613238565429973461219102033803649941331843964 : Int) * 1049243196403 * 622618968363089008162831423256627092193253123924198968968051470019944024307942597848072995898046630269740918003563828353865 := rfl
  have hBridge22 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0) = N3.frac (-31322058013599650286330992376601551326649079180085220929162325229176813603509099752062959613238565429973461219102033803649941331843964) (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31322058013599650286330992376601551326649079180085220929162325229176813603509099752062959613238565429973461219102033803649941331843964 : Int) * (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 : Int) = (-62644116027199300572661984753203102653298158360170441858324650458353627207018199504125919226477130859946922438204067607299882663687928 : Int) * 1 * 653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) = N3.frac (-62644116027199300572661984753203102653298158360170441858324650458353627207018199504125919226477130859946922438204067607299882663687928) (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1868056912679425979113885556813305899539487972792952946153980100246110424925566568201622174228567300587121563882754906513526651131790167615683946220531115523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50268431373 : Int) * (260341857590341188366876509337225870100870818949551746478938862200866991561670658453469724799339172369450820787522199024668172721 : Int) * (1868056912679425979113885556813305899539487972792952946153980100246110424925566568201622174228567300587121563882754906513526651131790167615683946220531115523 : Int) = (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933 : Int) * 1049243196403 * 1780385061426627349184120642219637782359251959830840214800069567171805981723353255432604980446523184761421812854816850232913457451599280385221041 := rfl
  have hBridge32 : ((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) = N3.frac (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933) (1868056912679425979113885556813305899539487972792952946153980100246110424925566568201622174228567300587121563882754906513526651131790167615683946220531115523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049243196403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50268431373 : Int) * (-50268431373 : Int) * (1100911285197984432138409 : Int) = (2526915192702010665129 : Int) * 1049243196403 * 1049243196403 := rfl
  have hBridge37 : (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) = N3.frac (2526915192702010665129) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082P02LogY ^ 2) = (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogY) := pow_two q11EdgeS000G006082P02LogY
  have hBridge39 : (q11EdgeS000G006082P02LogY ^ 2) = N3.frac (2526915192702010665129) (1100911285197984432138409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100911285197984432138409 - (2526915192702010665129 : Int) * 1) * (1100911285197984432138409 : Int) = (1098384370005282421473280 : Int) * 1 * 1100911285197984432138409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2)) = N3.frac (1098384370005282421473280) (1100911285197984432138409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1868056912679425979113885556813305899539487972792952946153980100246110424925566568201622174228567300587121563882754906513526651131790167615683946220531115523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100911285197984432138409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1863769172643558557669411100959036666545348195649319726243001143240476909811851539877384271160882525342857528615820951136532533672227869110265600276598620160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098384370005282421473280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933 : Int) * 1100911285197984432138409 * (1863769172643558557669411100959036666545348195649319726243001143240476909811851539877384271160882525342857528615820951136532533672227869110265600276598620160 : Int) = (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933 : Int) * 1868056912679425979113885556813305899539487972792952946153980100246110424925566568201622174228567300587121563882754906513526651131790167615683946220531115523 * (1098384370005282421473280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))) = N3.frac (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933) (1863769172643558557669411100959036666545348195649319726243001143240476909811851539877384271160882525342857528615820951136532533672227869110265600276598620160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1863769172643558557669411100959036666545348195649319726243001143240476909811851539877384271160882525342857528615820951136532533672227869110265600276598620160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933 : Int) * (931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 : Int) = (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933 : Int) * 1 * 1863769172643558557669411100959036666545348195649319726243001143240476909811851539877384271160882525342857528615820951136532533672227869110265600276598620160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2)))) = N3.frac (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933) (931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G006082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G006082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G006082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998974765031 : Int) * 549755813888 - (499487382515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G006082P02LogUp - q11EdgeS000G006082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998974765030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499487382515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998974765030 : Int) = (1 : Int) * 1099511627776 * (499487382515 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082P02LogUp - q11EdgeS000G006082P02LogDown) / q11EdgeS000G006082P02LogDown) = N3.frac (1) (998974765030) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1304638420850490990368587770671325666581743736954523808370100800268333836868296077914168989812617767740000270031074665795572773570559508377185920193619034112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62644116027199300572661984753203102653298158360170441858324650458353627207018199504125919226477130859946922438204067607299882663687928 : Int) * 931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 - (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933 : Int) * 653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595) * (1304638420850490990368587770671325666581743736954523808370100800268333836868296077914168989812617767740000270031074665795572773570559508377185920193619034112 : Int) = (-125104214394678416953805149311857830667799931329263395526560640308157374580915258234485620184927734742877281531028456452735502567961755018990403450938683695 : Int) * 653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 * 931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) = N3.frac (-125104214394678416953805149311857830667799931329263395526560640308157374580915258234485620184927734742877281531028456452735502567961755018990403450938683695) (1304638420850490990368587770671325666581743736954523808370100800268333836868296077914168989812617767740000270031074665795572773570559508377185920193619034112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1304638420850490990368587770671325666581743736954523808370100800268333836868296077914168989812617767740000270031074665795572773570559508377185920193619034112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-125104214394678416953805149311857830667799931329263395526560640308157374580915258234485620184927734742877281531028456452735502567961755018990403450938683695 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1304638420850490990368587770671325666581743736954523808370100800268333836868296077914168989812617767740000270031074665795572773570559508377185920193619034112) * (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 : Int) = (802759490838392245629239693704315970844968446037050763858526360514974081126321158987324292054002534603586288846673947095384244103586997900052470200078505771740420117249029 : Int) * 1304638420850490990368587770671325666581743736954523808370100800268333836868296077914168989812617767740000270031074665795572773570559508377185920193619034112 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) + ((q11EdgeS000G006082P02LogK : Rat) * L2.lo)) = N3.frac (802759490838392245629239693704315970844968446037050763858526360514974081126321158987324292054002534603586288846673947095384244103586997900052470200078505771740420117249029) (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62644116027199300572661984753203102653298158360170441858324650458353627207018199504125919226477130859946922438204067607299882663687928 : Int) * 931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 + (13086976801799405175075597755984132365365837349903849916988832584406986106418811591695965174808777382004356386456081476385579574522899175933 : Int) * 653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595) * (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 : Int) = (-625521071973391901551350521367616702280631072868463862511080302886888035060920109474622611061276389970873960332258934202688102454668105696837973934104955413 : Int) * 653278716506425843607564201236633201965456275537091596881395330790348994224004821346755699590134753848166094896738840607440954379147595 * 931884586321779278834705550479518333272674097824659863121500571620238454905925769938692135580441262671428764307910475568266266836113934555132800138299310080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) = N3.frac (-625521071973391901551350521367616702280631072868463862511080302886888035060920109474622611061276389970873960332258934202688102454668105696837973934104955413) (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998974765030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-625521071973391901551350521367616702280631072868463862511080302886888035060920109474622611061276389970873960332258934202688102454668105696837973934104955413 : Int) * 998974765030 + (1 : Int) * 6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560) * (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 : Int) = (-625521071966862014778828736646991366652920929195237628038004466974598269739397722245255702305888722409119826521033605266757860552211283766226850955470359061 : Int) * 6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 * 998974765030 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) + ((q11EdgeS000G006082P02LogUp - q11EdgeS000G006082P02LogDown) / q11EdgeS000G006082P02LogDown)) = N3.frac (-625521071966862014778828736646991366652920929195237628038004466974598269739397722245255702305888722409119826521033605266757860552211283766226850955470359061) (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-625521071966862014778828736646991366652920929195237628038004466974598269739397722245255702305888722409119826521033605266757860552211283766226850955470359061 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560) * (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 : Int) = (802759490839015001633882503965165227035245984828496744527606729695246549812318127917554979861794522221499370114243952004357905048326171597207554241190323560605686841066491 : Int) * 6523192104252454951842938853356628332908718684772619041850504001341669184341480389570844949063088838700001350155373328977863867852797541885929600968095170560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) + ((q11EdgeS000G006082P02LogUp - q11EdgeS000G006082P02LogDown) / q11EdgeS000G006082P02LogDown)) + ((q11EdgeS000G006082P02LogK : Rat) * L2.hi)) = N3.frac (802759490839015001633882503965165227035245984828496744527606729695246549812318127917554979861794522221499370114243952004357905048326171597207554241190323560605686841066491) (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418812546408 : Int) * 622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 ≤ (802759490838392245629239693704315970844968446037050763858526360514974081126321158987324292054002534603586288846673947095384244103586997900052470200078505771740420117249029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502621357364258101956244836316725193668217621614670309477115097719205133280822961115081283096089888295290652653077699058719954600386113146055683062872423650576650945429504 rfl
  have hInt115 : (802759490838392245629239693704315970844968446037050763858526360514974081126321158987324292054002534603586288846673947095384244103586997900052470200078505771740420117249029 : Int) * 1099511627776 < ((1418812546408 : Int)+1) * 622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119478719716702644030973911142364880194689662623441095118308028629449535941196271593930266764205296669843143099960071115102817220902714929918743298983576349423349054570495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) + ((q11EdgeS000G006082P02LogK : Rat) * L2.lo))) = N3.frac (1418812546408) 1099511627776 := root129_rdn_cert (1418812546408 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418812546410 : Int)-1) * 622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 < (802759490839015001633882503965165227035245984828496744527606729695246549812318127917554979861794522221499370114243952004357905048326171597207554241190323560605686841066491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565248748655391879330506926788536181599064327609745215250096803509065589938844655139515055417843423919826354397980583744984038291287799427016138566578927103520923258454015 rfl
  have hInt119 : (802759490839015001633882503965165227035245984828496744527606729695246549812318127917554979861794522221499370114243952004357905048326171597207554241190323560605686841066491 : Int) * 1099511627776 ≤ (1418812546410 : Int) * 622100077080960745987218747459090073862907284238111404595423126348654669222019232709011549860295184965133795753037770173822771821288828075974426361856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56851328425568866656711820670553892263842956628366189345326322839589079283174577569496494442451761045307441355057186428838733530001028648958287795277072896479076741545984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) + ((q11EdgeS000G006082P02LogUp - q11EdgeS000G006082P02LogDown) / q11EdgeS000G006082P02LogDown)) + ((q11EdgeS000G006082P02LogK : Rat) * L2.hi))) = N3.frac (1418812546410) 1099511627776 := root129_rup_cert (1418812546410 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082P02LogPositive.lo = N3.frac (177351568301) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G006082P02LogPositive.hi = N3.frac (709406273205) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418812546408 : Int) * 137438953472 = (177351568301 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) + ((q11EdgeS000G006082P02LogK : Rat) * L2.lo))) = q11EdgeS000G006082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418812546410 : Int) * 549755813888 = (709406273205 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082P02LogY * q11EdgeS000G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P02LogY) * q11EdgeS000G006082P02LogP6) / ((1 : Rat) - (q11EdgeS000G006082P02LogY ^ 2))))) + ((q11EdgeS000G006082P02LogUp - q11EdgeS000G006082P02LogDown) / q11EdgeS000G006082P02LogDown)) + ((q11EdgeS000G006082P02LogK : Rat) * L2.hi))) = q11EdgeS000G006082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082P02LogValue : QI := ⟨((177351568301 : Rat) / 137438953472), ((709406273205 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082P02LogValue_exact : logI q11EdgeS000G006082P02LogArgument = q11EdgeS000G006082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P02LogArgument q11EdgeS000G006082P02LogK q11EdgeS000G006082P02LogPositive q11EdgeS000G006082P02LogValue q11EdgeS000G006082P02LogK_exact q11EdgeS000G006082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P02LogArgument = N3.frac (90860742119300412266374752720076669130521481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (90860742119300412266374752720076669130521481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90860742119300412266374752720076669130521480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P02LogPositive.lo = N3.frac (177351568301) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G006082P02LogPositive.hi = N3.frac (709406273205) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G006082P02LogValue.lo = N3.frac (177351568301) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G006082P02LogValue.hi = N3.frac (709406273205) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (177351568301 : Int) * 137438953472 = (177351568301 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G006082P02LogPositive.lo = q11EdgeS000G006082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709406273205 : Int) * 549755813888 = (709406273205 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G006082P02LogPositive.hi = q11EdgeS000G006082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P02AtanMagnitude : Rat := ((9531919196392205957309 : Rat) / 57083734550000000000)
def q11EdgeS000G006082P02AtanReduced : Rat := ((57083734550000000000 : Rat) / 9531919196392205957309)
def q11EdgeS000G006082P02AtanRatio : Rat := ((57083734550000000000 : Rat) / 9531919196392205957309)
def q11EdgeS000G006082P02AtanDown : Rat := ((6584637217 : Rat) / 1099511627776)
def q11EdgeS000G006082P02AtanUp : Rat := ((3292318609 : Rat) / 549755813888)
def q11EdgeS000G006082P02AtanIndex : Nat := 0
theorem q11EdgeS000G006082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P02AtanArgument = q11EdgeS000G006082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P02AtanArgument = N3.frac (9531919196392205957309) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (9531919196392205957309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531919196392205957309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P02AtanMagnitude = N3.frac (9531919196392205957309) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531919196392205957309 : Int) * 57083734550000000000 = (9531919196392205957309 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082P02AtanArgument = q11EdgeS000G006082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P02AtanMagnitude = q11EdgeS000G006082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P02AtanMagnitude = N3.frac (9531919196392205957309) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (9531919196392205957309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9474835461842205957308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (9531919196392205957309 : Int) = (57083734550000000000 : Int) * 1 * (9531919196392205957309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P02AtanMagnitude) = N3.frac (57083734550000000000) (9531919196392205957309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P02AtanReduced = N3.frac (57083734550000000000) (9531919196392205957309) := rfl
  have hInt14 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 9531919196392205957309 = (57083734550000000000 : Int) * 9531919196392205957309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P02AtanMagnitude) = q11EdgeS000G006082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P02AtanIndex_exact : atIdx q11EdgeS000G006082P02AtanReduced = q11EdgeS000G006082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P02AtanReduced = N3.frac (57083734550000000000) (9531919196392205957309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531919196392205957309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531919196392205957308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 9531919196392205957309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9075249319992205957308 rfl
  have hBridge13 : q11EdgeS000G006082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P02AtanIndex]
theorem q11EdgeS000G006082P02AtanRatio_exact : (q11EdgeS000G006082P02AtanReduced - (q11EdgeS000G006082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P02AtanReduced * ((q11EdgeS000G006082P02AtanIndex : Rat) / 4)) = q11EdgeS000G006082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P02AtanReduced = N3.frac (57083734550000000000) (9531919196392205957309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 9531919196392205957309) * (9531919196392205957309 : Int) = (57083734550000000000 : Int) * 9531919196392205957309 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P02AtanReduced - ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (9531919196392205957309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531919196392205957309 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P02AtanReduced * ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P02AtanReduced * ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (9531919196392205957309 : Int) = (57083734550000000000 : Int) * 9531919196392205957309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P02AtanReduced - ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P02AtanReduced * ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (9531919196392205957309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P02AtanRatio = N3.frac (57083734550000000000) (9531919196392205957309) := rfl
  have hInt35 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531919196392205957309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 9531919196392205957309 = (57083734550000000000 : Int) * 9531919196392205957309 := rfl
  have hBridge38 : ((q11EdgeS000G006082P02AtanReduced - ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P02AtanReduced * ((q11EdgeS000G006082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P02AtanDown_exact : rdn q11EdgeS000G006082P02AtanRatio = q11EdgeS000G006082P02AtanDown := by
  have hBridge1 : q11EdgeS000G006082P02AtanRatio = N3.frac (57083734550000000000) (9531919196392205957309) := rfl
  have hInt2 : 0 < (9531919196392205957309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6584637217 : Int) * 9531919196392205957309 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4602739385574045430947 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((6584637217 : Int)+1) * 9531919196392205957309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4929179810818160526361 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P02AtanRatio) = N3.frac (6584637217) 1099511627776 := root129_rdn_cert (6584637217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6584637217 : Int) * 1099511627776 = (6584637217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P02AtanRatio) = q11EdgeS000G006082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P02AtanUp_exact : rup q11EdgeS000G006082P02AtanRatio = q11EdgeS000G006082P02AtanUp := by
  have hBridge1 : q11EdgeS000G006082P02AtanRatio = N3.frac (57083734550000000000) (9531919196392205957309) := rfl
  have hInt2 : 0 < (9531919196392205957309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6584637218 : Int)-1) * 9531919196392205957309 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4602739385574045430946 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (6584637218 : Int) * 9531919196392205957309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4929179810818160526362 rfl
  have hBridge5 : (rup q11EdgeS000G006082P02AtanRatio) = N3.frac (6584637218) 1099511627776 := root129_rup_cert (6584637218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P02AtanUp = N3.frac (3292318609) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6584637218 : Int) * 549755813888 = (3292318609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P02AtanRatio) = q11EdgeS000G006082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P02AtanH0 : Rat := ((8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G006082P02AtanH1 : Rat := ((2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G006082P02AtanH2 : Rat := ((1224393650111160053259136462798141485463473945499289727628426017431727943813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G006082P02AtanH3 : Rat := ((144684626187004452435447956890939298790620307139519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G006082P02AtanH4 : Rat := ((13297793798735405408222135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P02AtanP1 : Rat := ((43357447279501505089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082P02AtanP2 : Rat := ((1879868234594752464754186913016292897921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082P02AtanP3 : Rat := ((81506287873851547406933678989385196060566757435180939019969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082P02AtanP4 : Rat := ((3533904579438391287522931686886880632717770729161475804461991674268664126122241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082P02AtanP5 : Rat := ((153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082P02AtanP6 : Rat := ((6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082P02AtanH6_exact : hsum (-q11EdgeS000G006082P02AtanDown ^ 2) 6 0 = q11EdgeS000G006082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge8 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (-43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P02AtanH5_exact : hsum (-q11EdgeS000G006082P02AtanDown ^ 2) 5 1 = q11EdgeS000G006082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge8 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (-43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-43357447279501505089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH6)) = q11EdgeS000G006082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P02AtanDown ^ 2) 5 0 q11EdgeS000G006082P02AtanH6 q11EdgeS000G006082P02AtanH5 q11EdgeS000G006082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6fb3b7be9ae6519 : q11EdgeS000G006082P02AtanH4 = N3.frac (13297793798735405408222135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanH4_exact : hsum (-q11EdgeS000G006082P02AtanDown ^ 2) 4 2 = q11EdgeS000G006082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge8 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (-43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P02AtanH4 = N3.frac (13297793798735405408222135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6fb3b7be9ae6519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43357447279501505089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-43357447279501505089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH5) = N3.frac (-43357447279501505089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-43357447279501505089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297793798735405408222135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH5)) = N3.frac (13297793798735405408222135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297793798735405408222135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297793798735405408222135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH5)) = q11EdgeS000G006082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P02AtanDown ^ 2) 4 1 q11EdgeS000G006082P02AtanH5 q11EdgeS000G006082P02AtanH4 q11EdgeS000G006082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c00e6ccebe988f1b : q11EdgeS000G006082P02AtanH3 = N3.frac (144684626187004452435447956890939298790620307139519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanH3_exact : hsum (-q11EdgeS000G006082P02AtanDown ^ 2) 3 3 = q11EdgeS000G006082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge8 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (-43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P02AtanH3 = N3.frac (144684626187004452435447956890939298790620307139519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c00e6ccebe988f1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P02AtanH4 = N3.frac (13297793798735405408222135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6fb3b7be9ae6519
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-43357447279501505089 : Int) * (13297793798735405408222135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-576558393562352388120221138960022188144945015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH4) = N3.frac (-576558393562352388120221138960022188144945015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-576558393562352388120221138960022188144945015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684626187004452435447956890939298790620307139519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH4)) = N3.frac (144684626187004452435447956890939298790620307139519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684626187004452435447956890939298790620307139519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684626187004452435447956890939298790620307139519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH4)) = q11EdgeS000G006082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P02AtanDown ^ 2) 3 2 q11EdgeS000G006082P02AtanH4 q11EdgeS000G006082P02AtanH3 q11EdgeS000G006082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d22ab24031460e3 : q11EdgeS000G006082P02AtanH2 = N3.frac (1224393650111160053259136462798141485463473945499289727628426017431727943813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanH2_exact : hsum (-q11EdgeS000G006082P02AtanDown ^ 2) 2 4 = q11EdgeS000G006082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge8 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (-43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P02AtanH2 = N3.frac (1224393650111160053259136462798141485463473945499289727628426017431727943813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d22ab24031460e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P02AtanH3 = N3.frac (144684626187004452435447956890939298790620307139519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c00e6ccebe988f1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-43357447279501505089 : Int) * (144684626187004452435447956890939298790620307139519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-6273156052057428417741043340209200994479007102842069969416012811512191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH3) = N3.frac (-6273156052057428417741043340209200994479007102842069969416012811512191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-6273156052057428417741043340209200994479007102842069969416012811512191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224393650111160053259136462798141485463473945499289727628426017431727943813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH3)) = N3.frac (1224393650111160053259136462798141485463473945499289727628426017431727943813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224393650111160053259136462798141485463473945499289727628426017431727943813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224393650111160053259136462798141485463473945499289727628426017431727943813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH3)) = q11EdgeS000G006082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P02AtanDown ^ 2) 2 3 q11EdgeS000G006082P02AtanH3 q11EdgeS000G006082P02AtanH2 q11EdgeS000G006082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e14b9f62af19507 : q11EdgeS000G006082P02AtanH1 = N3.frac (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanH1_exact : hsum (-q11EdgeS000G006082P02AtanDown ^ 2) 1 5 = q11EdgeS000G006082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge8 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (-43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P02AtanH1 = N3.frac (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e14b9f62af19507
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P02AtanH2 = N3.frac (1224393650111160053259136462798141485463473945499289727628426017431727943813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5d22ab24031460e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-43357447279501505089 : Int) * (1224393650111160053259136462798141485463473945499289727628426017431727943813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-53086583134051034145183873493239932247004043606877525404882553196839158854545236008712725564357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH2) = N3.frac (-53086583134051034145183873493239932247004043606877525404882553196839158854545236008712725564357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-53086583134051034145183873493239932247004043606877525404882553196839158854545236008712725564357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH2)) = N3.frac (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH2)) = q11EdgeS000G006082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P02AtanDown ^ 2) 1 4 q11EdgeS000G006082P02AtanH2 q11EdgeS000G006082P02AtanH1 q11EdgeS000G006082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5cbdfd40493d23b6 : q11EdgeS000G006082P02AtanH0 = N3.frac (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanH0_exact : hsum (-q11EdgeS000G006082P02AtanDown ^ 2) 0 6 = q11EdgeS000G006082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge8 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (-43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P02AtanH0 = N3.frac (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cbdfd40493d23b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P02AtanH1 = N3.frac (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e14b9f62af19507
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-43357447279501505089 : Int) * (2467011939905517094132104886752339452433876719278327071763428174481466944117785290040512497686180923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-106963340122354192692552396890546565977801605007746611552017992069279243625756550487833592330933856889585778974859217147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH1) = N3.frac (-106963340122354192692552396890546565977801605007746611552017992069279243625756550487833592330933856889585778974859217147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-106963340122354192692552396890546565977801605007746611552017992069279243625756550487833592330933856889585778974859217147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH1)) = N3.frac (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P02AtanDown ^ 2)) * q11EdgeS000G006082P02AtanH1)) = q11EdgeS000G006082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P02AtanDown ^ 2) 0 5 q11EdgeS000G006082P02AtanH1 q11EdgeS000G006082P02AtanH0 q11EdgeS000G006082P02AtanH1_exact hBridge33
theorem q11EdgeS000G006082P02AtanP0_exact : (q11EdgeS000G006082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4da46d0a8f058392 : q11EdgeS000G006082P02AtanP1 = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanP1_exact : (q11EdgeS000G006082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P02AtanP1 = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4da46d0a8f058392
  have hBridge2 : q11EdgeS000G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge10 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (43357447279501505089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02AtanP0 * (q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43357447279501505089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (43357447279501505089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P02AtanP0 * (q11EdgeS000G006082P02AtanDown ^ 2)) = q11EdgeS000G006082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02AtanDown ^ 2) 0 q11EdgeS000G006082P02AtanP0 q11EdgeS000G006082P02AtanP1 q11EdgeS000G006082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc99a792ca8e4a92 : q11EdgeS000G006082P02AtanP2 = N3.frac (1879868234594752464754186913016292897921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanP2_exact : (q11EdgeS000G006082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P02AtanP2 = N3.frac (1879868234594752464754186913016292897921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc99a792ca8e4a92
  have hBridge2 : q11EdgeS000G006082P02AtanP1 = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4da46d0a8f058392
  have hBridge3 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge10 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43357447279501505089 : Int) * (43357447279501505089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1879868234594752464754186913016292897921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02AtanP1 * (q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (1879868234594752464754186913016292897921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1879868234594752464754186913016292897921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1879868234594752464754186913016292897921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P02AtanP1 * (q11EdgeS000G006082P02AtanDown ^ 2)) = q11EdgeS000G006082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02AtanDown ^ 2) 1 q11EdgeS000G006082P02AtanP1 q11EdgeS000G006082P02AtanP2 q11EdgeS000G006082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_475ef252eda0e7a8 : q11EdgeS000G006082P02AtanP3 = N3.frac (81506287873851547406933678989385196060566757435180939019969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanP3_exact : (q11EdgeS000G006082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P02AtanP3 = N3.frac (81506287873851547406933678989385196060566757435180939019969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_475ef252eda0e7a8
  have hBridge2 : q11EdgeS000G006082P02AtanP2 = N3.frac (1879868234594752464754186913016292897921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc99a792ca8e4a92
  have hBridge3 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge10 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1879868234594752464754186913016292897921 : Int) * (43357447279501505089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (81506287873851547406933678989385196060566757435180939019969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02AtanP2 * (q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (81506287873851547406933678989385196060566757435180939019969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81506287873851547406933678989385196060566757435180939019969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (81506287873851547406933678989385196060566757435180939019969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P02AtanP2 * (q11EdgeS000G006082P02AtanDown ^ 2)) = q11EdgeS000G006082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02AtanDown ^ 2) 2 q11EdgeS000G006082P02AtanP2 q11EdgeS000G006082P02AtanP3 q11EdgeS000G006082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f9875b85e2a7bfaa : q11EdgeS000G006082P02AtanP4 = N3.frac (3533904579438391287522931686886880632717770729161475804461991674268664126122241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanP4_exact : (q11EdgeS000G006082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P02AtanP4 = N3.frac (3533904579438391287522931686886880632717770729161475804461991674268664126122241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9875b85e2a7bfaa
  have hBridge2 : q11EdgeS000G006082P02AtanP3 = N3.frac (81506287873851547406933678989385196060566757435180939019969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_475ef252eda0e7a8
  have hBridge3 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge10 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81506287873851547406933678989385196060566757435180939019969 : Int) * (43357447279501505089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3533904579438391287522931686886880632717770729161475804461991674268664126122241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02AtanP3 * (q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (3533904579438391287522931686886880632717770729161475804461991674268664126122241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3533904579438391287522931686886880632717770729161475804461991674268664126122241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3533904579438391287522931686886880632717770729161475804461991674268664126122241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P02AtanP3 * (q11EdgeS000G006082P02AtanDown ^ 2)) = q11EdgeS000G006082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02AtanDown ^ 2) 3 q11EdgeS000G006082P02AtanP3 q11EdgeS000G006082P02AtanP4 q11EdgeS000G006082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26fc5dd7589aa7fc : q11EdgeS000G006082P02AtanP5 = N3.frac (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanP5_exact : (q11EdgeS000G006082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P02AtanP5 = N3.frac (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26fc5dd7589aa7fc
  have hBridge2 : q11EdgeS000G006082P02AtanP4 = N3.frac (3533904579438391287522931686886880632717770729161475804461991674268664126122241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9875b85e2a7bfaa
  have hBridge3 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge10 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3533904579438391287522931686886880632717770729161475804461991674268664126122241 : Int) * (43357447279501505089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02AtanP4 * (q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P02AtanP4 * (q11EdgeS000G006082P02AtanDown ^ 2)) = q11EdgeS000G006082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02AtanDown ^ 2) 4 q11EdgeS000G006082P02AtanP4 q11EdgeS000G006082P02AtanP5 q11EdgeS000G006082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b02a15d08c02d201 : q11EdgeS000G006082P02AtanP6 = N3.frac (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanP6_exact : (q11EdgeS000G006082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P02AtanP6 = N3.frac (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b02a15d08c02d201
  have hBridge2 : q11EdgeS000G006082P02AtanP5 = N3.frac (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26fc5dd7589aa7fc
  have hBridge3 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6584637217 : Int) * (6584637217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43357447279501505089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P02AtanDown ^ 2) = (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanDown) := pow_two q11EdgeS000G006082P02AtanDown
  have hBridge10 : (q11EdgeS000G006082P02AtanDown ^ 2) = N3.frac (43357447279501505089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153221081493788988807977199110382475115000032080671576991204637795128603461825036279314280697584449 : Int) * (43357447279501505089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P02AtanP5 * (q11EdgeS000G006082P02AtanDown ^ 2)) = N3.frac (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P02AtanP5 * (q11EdgeS000G006082P02AtanDown ^ 2)) = q11EdgeS000G006082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P02AtanDown ^ 2) 5 q11EdgeS000G006082P02AtanP5 q11EdgeS000G006082P02AtanP6 q11EdgeS000G006082P02AtanP5_exact hBridge19
def q11EdgeS000G006082P02AtanSeries : QI := ⟨((925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Rat) / (45045 * 2 ^ 520)), ((925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P02AtanShifted : QI := ⟨((925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Rat) / (45045 * 2 ^ 520)), ((925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P02AtanPositive : QI := ⟨((4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G006082P02AtanValue : QI := ⟨((1720524267677 : Rat) / 1099511627776), ((1720524267679 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_88c6a94bbd38b3e3 : q11EdgeS000G006082P02AtanSeries.lo = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0d169fdda83f279 : q11EdgeS000G006082P02AtanSeries.hi = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanSeries_exact : atser q11EdgeS000G006082P02AtanRatio = q11EdgeS000G006082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P02AtanRatio q11EdgeS000G006082P02AtanDown q11EdgeS000G006082P02AtanUp q11EdgeS000G006082P02AtanH0 q11EdgeS000G006082P02AtanP6 q11EdgeS000G006082P02AtanSeries
    q11EdgeS000G006082P02AtanDown_exact q11EdgeS000G006082P02AtanUp_exact q11EdgeS000G006082P02AtanH0_exact q11EdgeS000G006082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P02AtanDown = N3.frac (6584637217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P02AtanUp = N3.frac (3292318609) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G006082P02AtanH0 = N3.frac (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cbdfd40493d23b6
  have hBridge7 : q11EdgeS000G006082P02AtanP6 = N3.frac (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b02a15d08c02d201
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6584637217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6584637217 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6584637217 : Int) * (8947388864231015908965067378593545597986452770548251725346682652421274731044728982841233315523346652068514905106595205330693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (58915309710386907439890466613999689460488117174764779805002228820621400756618787752094939291575332197602693278084110141174237920201381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanH0) = N3.frac (58915309710386907439890466613999689460488117174764779805002228820621400756618787752094939291575332197602693278084110141174237920201381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6584637217 : Int) * (6643274962975159800303811364841858475473966437027614950633564584301323661715634633648199516539010827367977342180760961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (43743555563970534267602764219885266637052761115860920260687387091163629725295485879494095021644177726253145761336182565181285537 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanP6) = N3.frac (43743555563970534267602764219885266637052761115860920260687387091163629725295485879494095021644177726253145761336182565181285537) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (43743555563970534267602764219885266637052761115860920260687387091163629725295485879494095021644177726253145761336182565181285537 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (43743555563970534267602764219885266637052761115860920260687387091163629725295485879494095021644177726253145761336182565181285537 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanP6) / (13 : Rat)) = N3.frac (43743555563970534267602764219885266637052761115860920260687387091163629725295485879494095021644177726253145761336182565181285537) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((58915309710386907439890466613999689460488117174764779805002228820621400756618787752094939291575332197602693278084110141174237920201381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (43743555563970534267602764219885266637052761115860920260687387091163629725295485879494095021644177726253145761336182565181285537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanH0) - ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanP6) / (13 : Rat))) = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((58915309710386907439890466613999689460488117174764779805002228820621400756618787752094939291575332197602693278084110141174237920201381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (43743555563970534267602764219885266637052761115860920260687387091163629725295485879494095021644177726253145761336182565181285537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (925915108033229769890508287805728648455340198348293889682500295524736743701363863699264206151127783359337970749247647308525691223621702756005627206283671963433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanH0) + ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanP6) / (13 : Rat))) = N3.frac (925915108033229769890508287805728648455340198348293889682500295524736743701363863699264206151127783359337970749247647308525691223621702756005627206283671963433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3292318609 : Int) * 1099511627776 - (6584637217 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082P02AtanUp - q11EdgeS000G006082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((925915108033229769890508287805728648455340198348293889682500295524736743701363863699264206151127783359337970749247647308525691223621702756005627206283671963433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanH0) + ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P02AtanUp - q11EdgeS000G006082P02AtanDown)) = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P02AtanSeries.lo = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88c6a94bbd38b3e3
  have hBridge52 : q11EdgeS000G006082P02AtanSeries.hi = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d169fdda83f279
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanH0) - ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanP6) / (13 : Rat))) = q11EdgeS000G006082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanH0) + ((q11EdgeS000G006082P02AtanDown * q11EdgeS000G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P02AtanUp - q11EdgeS000G006082P02AtanDown)) = q11EdgeS000G006082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a3a4f81381829846 : q11EdgeS000G006082P02AtanShifted.lo = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83c5e484cc3d1f98 : q11EdgeS000G006082P02AtanShifted.hi = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanShifted_exact : atanS q11EdgeS000G006082P02AtanReduced = q11EdgeS000G006082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P02AtanReduced q11EdgeS000G006082P02AtanRatio q11EdgeS000G006082P02AtanIndex q11EdgeS000G006082P02AtanSeries q11EdgeS000G006082P02AtanShifted
    q11EdgeS000G006082P02AtanIndex_exact q11EdgeS000G006082P02AtanRatio_exact q11EdgeS000G006082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P02AtanSeries.lo = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88c6a94bbd38b3e3
  have hBridge5 : q11EdgeS000G006082P02AtanSeries.hi = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d169fdda83f279
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P02AtanSeries.lo) = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P02AtanSeries.hi) = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P02AtanShifted.lo = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a4f81381829846
  have hBridge17 : q11EdgeS000G006082P02AtanShifted.hi = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83c5e484cc3d1f98
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P02AtanSeries.lo) = q11EdgeS000G006082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P02AtanSeries.hi) = q11EdgeS000G006082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9032898e08e6c9ee : q11EdgeS000G006082P02AtanPositive.lo = N3.frac (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bcf637a22c53b4d : q11EdgeS000G006082P02AtanPositive.hi = N3.frac (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P02AtanPositive_exact : atanP q11EdgeS000G006082P02AtanMagnitude = q11EdgeS000G006082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P02AtanMagnitude q11EdgeS000G006082P02AtanReduced q11EdgeS000G006082P02AtanShifted q11EdgeS000G006082P02AtanPositive
    q11EdgeS000G006082P02AtanReduced_exact q11EdgeS000G006082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P02AtanMagnitude = N3.frac (9531919196392205957309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (9531919196392205957309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9474835461842205957308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P02AtanShifted.lo = N3.frac (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a4f81381829846
  have hBridge24 : q11EdgeS000G006082P02AtanShifted.hi = N3.frac (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83c5e484cc3d1f98
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (925915108173848933339492157868312695671373374590739493018843921015187468947688733674400548509446971771832966590142051420889452551947156820479168017905512941353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P02AtanShifted.hi) = N3.frac (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (925915108033229769890508287502585808397024395873806733638695397729961109168447686292700613609363829363040253604353568808531539580687402629945882029577363192023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P02AtanShifted.lo) = N3.frac (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P02AtanPositive.lo = N3.frac (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9032898e08e6c9ee
  have hBridge46 : q11EdgeS000G006082P02AtanPositive.hi = N3.frac (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bcf637a22c53b4d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P02AtanShifted.hi) = q11EdgeS000G006082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P02AtanShifted.lo) = q11EdgeS000G006082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P02AtanValue_exact : atanI q11EdgeS000G006082P02AtanArgument = q11EdgeS000G006082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P02AtanArgument q11EdgeS000G006082P02AtanMagnitude q11EdgeS000G006082P02AtanPositive q11EdgeS000G006082P02AtanValue
    q11EdgeS000G006082P02AtanMagnitude_exact q11EdgeS000G006082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P02AtanArgument = N3.frac (9531919196392205957309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (9531919196392205957309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531919196392205957309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P02AtanPositive.lo = N3.frac (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9032898e08e6c9ee
  have hBridge10 : q11EdgeS000G006082P02AtanPositive.hi = N3.frac (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bcf637a22c53b4d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720524267677 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 686875284731254366887931503517363384416826867500491265882817447589583685572909211198410611671128799144015685940696260285590404211369487372772118496184776640112748749737951232 rfl
  have hInt13 : (4614614166535341097928883807400847775040836258858186697590228051924046985277482766479164416382677532633840626304342384563867867388669839094457879639522093272412022245989749307 : Int) * 1099511627776 < ((1720524267677 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2262122313922379843806951094354620691815145951779705802962679745928223251608062095295927414505278256033218127789822607686613422210818663228971552009084061759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P02AtanPositive.lo) = N3.frac (1720524267677) 1099511627776 := root129_rdn_cert (1720524267677 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720524267679 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 686875300943540123261160121753190968623787976839107091596697341751208739842223629167637897665261316646485843910348604907375835657027262098551265381296105145878453218101428223 rfl
  have hInt17 : (4614614166538023195635145363966460285222315680139114091561860109228860643804755468957177110105220327520972211626145983610283934394548914951930083578234141617990663999394999749 : Int) * 1099511627776 ≤ (1720524267679 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2262122297710094087433722476118793107608184842441089977248799851766598197338747677326700128511145738530747969820170263064827990765160888503192405123972733254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G006082P02AtanPositive.hi) = N3.frac (1720524267679) 1099511627776 := root129_rup_cert (1720524267679 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P02AtanValue.lo = N3.frac (1720524267677) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082P02AtanValue.hi = N3.frac (1720524267679) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720524267677 : Int) * 1099511627776 = (1720524267677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P02AtanPositive.lo) = q11EdgeS000G006082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720524267679 : Int) * 1099511627776 = (1720524267679 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P02AtanPositive.hi) = q11EdgeS000G006082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P02 : EV := ⟨⟨((-2828241241 : Rat) / 4294967296), ((-724029757693 : Rat) / 1099511627776)⟩, ⟨((177351568301 : Rat) / 274877906944), ((709406273205 : Rat) / 1099511627776)⟩, ⟨((1720524267677 : Rat) / 1099511627776), ((1720524267679 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082P02AtU_exact : edge q11EdgeS000G006082P02U q11EdgeS000G006082Y = q11EdgeS000G006082P02 := by
  refine q11Edge082_exact q11EdgeS000G006082P02U q11EdgeS000G006082Y q11EdgeS000G006082P02LogArgument q11EdgeS000G006082P02AtanArgument q11EdgeS000G006082P02LogValue q11EdgeS000G006082P02AtanValue q11EdgeS000G006082P02
    q11EdgeS000G006082P02LogArgument_exact q11EdgeS000G006082P02AtanArgument_exact q11EdgeS000G006082P02LogValue_exact q11EdgeS000G006082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P02U = N3.frac (9531919196392205957309) (5000124275004297205000) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (5000124275004297205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000124275004297204999 rfl
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (9531919196392205957309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531919196392205957309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P02LogValue.lo = N3.frac (177351568301) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G006082P02LogValue.hi = N3.frac (709406273205) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (177351568301 : Int) * (274877906944 : Int) = (177351568301 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.lo) = N3.frac (177351568301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (709406273205 : Int) * (1099511627776 : Int) = (709406273205 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.hi) = N3.frac (709406273205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P02AtanValue.lo = N3.frac (1720524267677) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082P02AtanValue.hi = N3.frac (1720524267679) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((177351568301 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97526338643 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.lo) - (1 : Rat)) = N3.frac (-97526338643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374423695173066672316109291520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531919196392205957309 : Int) * (-97526338643 : Int) * (1374423695173066672316109291520000 : Int) = (-929613179465058702038319534991687 : Int) * 5000124275004297205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.lo) - (1 : Rat))) = N3.frac (-929613179465058702038319534991687) (1374423695173066672316109291520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1720524267677 : Int) * (8590148094831666701975683072 : Int) = (153459297785792208031796875 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.lo) = N3.frac (153459297785792208031796875) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374423695173066672316109291520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374423695173066672316109291520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-929613179465058702038319534991687 : Int) * 8590148094831666701975683072 + (153459297785792208031796875 : Int) * 1374423695173066672316109291520000) * (1374423695173066672316109291520000 : Int) = (-905059691819331948753232034991687 : Int) * 1374423695173066672316109291520000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.lo)) = N3.frac (-905059691819331948753232034991687) (1374423695173066672316109291520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((709406273205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390105354571 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390105354571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531919196392205957309 : Int) * (-390105354571 : Int) * (5497694780692266689264437166080000 : Int) = (-3718452717850702888956885934009439 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3718452717850702888956885934009439) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1720524267679 : Int) * (8590148094831666701975683072 : Int) = (153459297785970594702265625 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.hi) = N3.frac (153459297785970594702265625) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3718452717850702888956885934009439 : Int) * 8590148094831666701975683072 + (153459297785970594702265625 : Int) * 5497694780692266689264437166080000) * (5497694780692266689264437166080000 : Int) = (-3620238767267681708347435934009439 : Int) * 5497694780692266689264437166080000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.hi)) = N3.frac (-3620238767267681708347435934009439) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374423695173066672316109291520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-724029757696 : Int) * 1374423695173066672316109291520000 ≤ (-905059691819331948753232034991687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1077845663737272921941063539621888 rfl
  have hInt80 : (-905059691819331948753232034991687 : Int) * 1099511627776 < ((-724029757696 : Int)+1) * 1374423695173066672316109291520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296578031435793750375045751898111 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.lo))) = N3.frac (-724029757696) 1099511627776 := root129_rdn_cert (-724029757696 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497694780692266689264437166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-724029757693 : Int)-1) * 5497694780692266689264437166080000 < (-3620238767267681708347435934009439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3921977544808261689597242780942335 rfl
  have hInt84 : (-3620238767267681708347435934009439 : Int) * 1099511627776 ≤ (-724029757693 : Int) * 5497694780692266689264437166080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1575717235884004999667194385137664 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.hi))) = N3.frac (-724029757693) 1099511627776 := root129_rup_cert (-724029757693 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P02.g.lo = N3.frac (-2828241241) (4294967296) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-724029757696 : Int) * 4294967296 = (-2828241241 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.lo))) = q11EdgeS000G006082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P02.g.hi = N3.frac (-724029757693) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-724029757693 : Int) * 1099511627776 = (-724029757693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P02AtanValue.hi))) = q11EdgeS000G006082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P02.l.lo = N3.frac (177351568301) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177351568301 : Int) * 274877906944 = (177351568301 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.lo) = q11EdgeS000G006082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P02.l.hi = N3.frac (709406273205) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (709406273205 : Int) * 1099511627776 = (709406273205 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P02LogValue.hi) = q11EdgeS000G006082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P02.a.lo = N3.frac (1720524267677) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720524267677 : Int) * 1099511627776 = (1720524267677 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082P02AtanValue.lo = q11EdgeS000G006082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P02.a.hi = N3.frac (1720524267679) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720524267679 : Int) * 1099511627776 = (1720524267679 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082P02AtanValue.hi = q11EdgeS000G006082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P02_exact : edge (q11EdgeS000G006082X - pinnedEdge 2) q11EdgeS000G006082Y = q11EdgeS000G006082P02 := by
  rw [q11EdgeS000G006082P02U_exact]
  exact q11EdgeS000G006082P02AtU_exact

end Li2Lean.P0.Q11Data
end
