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
def q11EdgeS000G006082F01U : Rat := ((19532167746400800367309 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082F01LogArgument : Rat := ((381508835426289895393738746165463029315901481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082F01AtanArgument : Rat := ((19532167746400800367309 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082F01U_exact : q11EdgeS000G006082X + frequencyEdge 1 = q11EdgeS000G006082F01U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 2 + (3 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (19532167746400800367309 : Int) * 5000124275004297205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G006082X + frequencyEdge 1) = N3.frac (19532167746400800367309) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082F01U = N3.frac (19532167746400800367309) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19532167746400800367309 : Int) * 5000124275004297205000 = (19532167746400800367309 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X + frequencyEdge 1) = q11EdgeS000G006082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082F01LogArgument_exact : q11EdgeS000G006082F01U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082F01LogArgument := by
  have hBridge1 : q11EdgeS000G006082F01U = N3.frac (19532167746400800367309) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19532167746400800367309 : Int) * (19532167746400800367309 : Int) * (25001242765487248743070321215970812025000000 : Int) = (381505576873539720530036246165463029315901481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082F01U * q11EdgeS000G006082F01U) = N3.frac (381505576873539720530036246165463029315901481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01U ^ 2) = (q11EdgeS000G006082F01U * q11EdgeS000G006082F01U) := pow_two q11EdgeS000G006082F01U
  have hBridge8 : (q11EdgeS000G006082F01U ^ 2) = N3.frac (381505576873539720530036246165463029315901481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381505576873539720530036246165463029315901481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (381508835426289895393738746165463029315901481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082F01U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (381508835426289895393738746165463029315901481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082F01LogArgument = N3.frac (381508835426289895393738746165463029315901481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381508835426289895393738746165463029315901481 : Int) * 25001242765487248743070321215970812025000000 = (381508835426289895393738746165463029315901481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082F01U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082F01AtanArgument_exact : q11EdgeS000G006082F01U / q11EdgeS000G006082Y = q11EdgeS000G006082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G006082F01U = N3.frac (19532167746400800367309) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19532167746400800367309 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (19532167746400800367309 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082F01U / q11EdgeS000G006082Y) = N3.frac (19532167746400800367309) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082F01AtanArgument = N3.frac (19532167746400800367309) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19532167746400800367309 : Int) * 57083734550000000000 = (19532167746400800367309 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082F01U / q11EdgeS000G006082Y) = q11EdgeS000G006082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082F01LogK : Int := 4
def q11EdgeS000G006082F01LogDown : Rat := ((1048631373511 : Rat) / 1099511627776)
def q11EdgeS000G006082F01LogUp : Rat := ((131078921689 : Rat) / 137438953472)
def q11EdgeS000G006082F01LogY : Rat := ((-50880254265 : Rat) / 2148143001287)
theorem q11EdgeS000G006082F01LogK_exact : logRed q11EdgeS000G006082F01LogArgument = q11EdgeS000G006082F01LogK := by
  have hBridge1 : q11EdgeS000G006082F01LogArgument = N3.frac (381508835426289895393738746165463029315901481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9837130969354630194151748843028964497143079 : Int) * 381508835426289895393738746165463029315901481 + (150110633109611100639348657555772081581078637 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082F01LogArgument.num = (381508835426289895393738746165463029315901481 : Int) ∧ q11EdgeS000G006082F01LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-9837130969354630194151748843028964497143079) (150110633109611100639348657555772081581078637) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381508835426289895393738746165463029315901481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381508835426289895393738746165463029315901481 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381508835426289895393738746165463029315901481 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400019884247795979889125139455532992400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381508835426289895393738746165463029315901481 : Int) * 1 * (400019884247795979889125139455532992400000000 : Int) = (381508835426289895393738746165463029315901481 : Int) * 25001242765487248743070321215970812025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082F01LogArgument / pow2z (4 : Int)) = N3.frac (381508835426289895393738746165463029315901481) (400019884247795979889125139455532992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400019884247795979889125139455532992400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400019884247795979889125139455532992399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381508835426289895393738746165463029315901481 : Int) * 3 ≤ (4 : Int) * 400019884247795979889125139455532992400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455553030712314233375284319325742881652295557 rfl
  have hBridge42 : (q11EdgeS000G006082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400019884247795979889125139455532992400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400019884247795979889125139455532992399999999 rfl
  have hInt45 : (2 : Int) * 400019884247795979889125139455532992400000000 ≤ (381508835426289895393738746165463029315901481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344486737783277726402965959585323103147704443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G006082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381508835426289895393738746165463029315901481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G006082F01LogDown_exact : rdn (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK) = q11EdgeS000G006082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogArgument = N3.frac (381508835426289895393738746165463029315901481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400019884247795979889125139455532992400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381508835426289895393738746165463029315901481 : Int) * 1 * (400019884247795979889125139455532992400000000 : Int) = (381508835426289895393738746165463029315901481 : Int) * 25001242765487248743070321215970812025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK) = N3.frac (381508835426289895393738746165463029315901481) (400019884247795979889125139455532992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400019884247795979889125139455532992400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048631373511 : Int) * 400019884247795979889125139455532992400000000 ≤ (381508835426289895393738746165463029315901481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8566283193024755454553066886920778759136256 rfl
  have hInt18 : (381508835426289895393738746165463029315901481 : Int) * 1099511627776 < ((1048631373511 : Int)+1) * 400019884247795979889125139455532992400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391453601054771224434572072568612213640863743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK)) = N3.frac (1048631373511) 1099511627776 := root129_rdn_cert (1048631373511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F01LogDown = N3.frac (1048631373511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048631373511 : Int) * 1099511627776 = (1048631373511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK)) = q11EdgeS000G006082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F01LogUp_exact : rup (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK) = q11EdgeS000G006082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogArgument = N3.frac (381508835426289895393738746165463029315901481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400019884247795979889125139455532992400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381508835426289895393738746165463029315901481 : Int) * 1 * (400019884247795979889125139455532992400000000 : Int) = (381508835426289895393738746165463029315901481 : Int) * 25001242765487248743070321215970812025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK) = N3.frac (381508835426289895393738746165463029315901481) (400019884247795979889125139455532992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400019884247795979889125139455532992400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048631373512 : Int)-1) * 400019884247795979889125139455532992400000000 < (381508835426289895393738746165463029315901481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8566283193024755454553066886920778759136255 rfl
  have hInt18 : (381508835426289895393738746165463029315901481 : Int) * 1099511627776 ≤ (1048631373512 : Int) * 400019884247795979889125139455532992400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391453601054771224434572072568612213640863744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK)) = N3.frac (1048631373512) 1099511627776 := root129_rup_cert (1048631373512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F01LogUp = N3.frac (131078921689) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048631373512 : Int) * 137438953472 = (131078921689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082F01LogArgument / pow2z q11EdgeS000G006082F01LogK)) = q11EdgeS000G006082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F01LogY_exact : logCoordinate q11EdgeS000G006082F01LogDown = q11EdgeS000G006082F01LogY := by
  have hBridge1 : q11EdgeS000G006082F01LogDown = N3.frac (1048631373511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048631373511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50880254265 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082F01LogDown - (1 : Rat)) = N3.frac (-50880254265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048631373511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148143001287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082F01LogDown + (1 : Rat)) = N3.frac (2148143001287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50880254265 : Int) * 1099511627776 * (2148143001287 : Int) = (-50880254265 : Int) * 1099511627776 * (2148143001287 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082F01LogDown - (1 : Rat)) / (q11EdgeS000G006082F01LogDown + (1 : Rat))) = N3.frac (-50880254265) (2148143001287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082F01LogDown = ((q11EdgeS000G006082F01LogDown - (1 : Rat)) / (q11EdgeS000G006082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082F01LogDown = N3.frac (-50880254265) (2148143001287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt23 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50880254265 : Int) * 2148143001287 = (-50880254265 : Int) * 2148143001287 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082F01LogDown = q11EdgeS000G006082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082F01LogH0 : Rat := ((161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148 : Rat) / 161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373)
def q11EdgeS000G006082F01LogH1 : Rat := ((34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597 : Rat) / 104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751)
def q11EdgeS000G006082F01LogH2 : Rat := ((7569094564134744508417735700263369123019464781851050553932138508577494518368 : Rat) / 37830306733708373490485121831114318994845825279868523077391804044791595192465)
def q11EdgeS000G006082F01LogH3 : Rat := ((234333828179018681572914950916812099399555177600471 : Rat) / 1639621032218614412062382239087975750568201718340397)
def q11EdgeS000G006082F01LogH4 : Rat := ((50783001096228160376432084 : Rat) / 456837317043853688281980531)
def q11EdgeS000G006082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F01LogP1 : Rat := ((2588800274071050690225 : Rat) / 4614518353978320083656369)
def q11EdgeS000G006082F01LogP2 : Rat := ((6701886859030347168649786443881448910550625 : Rat) / 21293779639202784572238730377765918838548074264161)
def q11EdgeS000G006082F01LogP3 : Rat := ((17349846537450935811659654796515722371287084664038946191055140625 : Rat) / 98260536970671099975286030730167062324274870856801358642576114402056091409)
def q11EdgeS000G006082F01LogP4 : Rat := ((44915287471243652462564642033455905396173608510469642933082783762264633712440687890625 : Rat) / 453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921)
def q11EdgeS000G006082F01LogP5 : Rat := ((116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625 : Rat) / 2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849)
def q11EdgeS000G006082F01LogP6 : Rat := ((301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625 : Rat) / 9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281)
theorem q11EdgeS000G006082F01LogH6_exact : hsum (q11EdgeS000G006082F01LogY ^ 2) 6 0 = q11EdgeS000G006082F01LogH6 := by
  have hBridge1 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt2 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge6 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge8 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082F01LogH5_exact : hsum (q11EdgeS000G006082F01LogY ^ 2) 5 1 = q11EdgeS000G006082F01LogH5 := by
  have hBridge1 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt2 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge6 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge8 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588800274071050690225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614518353978320083656369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH6)) = q11EdgeS000G006082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 5 0 q11EdgeS000G006082F01LogH6 q11EdgeS000G006082F01LogH5 q11EdgeS000G006082F01LogH6_exact hBridge32
theorem q11EdgeS000G006082F01LogH4_exact : hsum (q11EdgeS000G006082F01LogY ^ 2) 4 2 = q11EdgeS000G006082F01LogH4 := by
  have hBridge1 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt2 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge6 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge8 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogH4 = N3.frac (50783001096228160376432084) (456837317043853688281980531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50759701893761520920220059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588800274071050690225 : Int) * (1 : Int) * (50759701893761520920220059 : Int) = (2588800274071050690225 : Int) * 4614518353978320083656369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH5) = N3.frac (2588800274071050690225) (50759701893761520920220059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50759701893761520920220059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456837317043853688281980531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50759701893761520920220059 + (2588800274071050690225 : Int) * 9) * (456837317043853688281980531 : Int) = (50783001096228160376432084 : Int) * 9 * 50759701893761520920220059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH5)) = N3.frac (50783001096228160376432084) (456837317043853688281980531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456837317043853688281980531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456837317043853688281980531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50783001096228160376432084 : Int) * 456837317043853688281980531 = (50783001096228160376432084 : Int) * 456837317043853688281980531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH5)) = q11EdgeS000G006082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 4 1 q11EdgeS000G006082F01LogH5 q11EdgeS000G006082F01LogH4 q11EdgeS000G006082F01LogH5_exact hBridge32
theorem q11EdgeS000G006082F01LogH3_exact : hsum (q11EdgeS000G006082F01LogY ^ 2) 3 3 = q11EdgeS000G006082F01LogH3 := by
  have hBridge1 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt2 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge6 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge8 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogH3 = N3.frac (234333828179018681572914950916812099399555177600471) (1639621032218614412062382239087975750568201718340397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F01LogH4 = N3.frac (50783001096228160376432084) (456837317043853688281980531) := rfl
  have hInt19 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456837317043853688281980531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234231576031230630294626034155425107224028816905771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588800274071050690225 : Int) * (50783001096228160376432084 : Int) * (234231576031230630294626034155425107224028816905771 : Int) = (14607449684007325469845251626713167932337242100 : Int) * 4614518353978320083656369 * 456837317043853688281980531 := rfl
  have hBridge23 : ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH4) = N3.frac (14607449684007325469845251626713167932337242100) (234231576031230630294626034155425107224028816905771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234231576031230630294626034155425107224028816905771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1639621032218614412062382239087975750568201718340397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234231576031230630294626034155425107224028816905771 + (14607449684007325469845251626713167932337242100 : Int) * 7) * (1639621032218614412062382239087975750568201718340397 : Int) = (234333828179018681572914950916812099399555177600471 : Int) * 7 * 234231576031230630294626034155425107224028816905771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH4)) = N3.frac (234333828179018681572914950916812099399555177600471) (1639621032218614412062382239087975750568201718340397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1639621032218614412062382239087975750568201718340397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1639621032218614412062382239087975750568201718340397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234333828179018681572914950916812099399555177600471 : Int) * 1639621032218614412062382239087975750568201718340397 = (234333828179018681572914950916812099399555177600471 : Int) * 1639621032218614412062382239087975750568201718340397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH4)) = q11EdgeS000G006082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 3 2 q11EdgeS000G006082F01LogH4 q11EdgeS000G006082F01LogH3 q11EdgeS000G006082F01LogH4_exact hBridge32
theorem q11EdgeS000G006082F01LogH2_exact : hsum (q11EdgeS000G006082F01LogY ^ 2) 2 4 = q11EdgeS000G006082F01LogH2 := by
  have hBridge1 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt2 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge6 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge8 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogH2 = N3.frac (7569094564134744508417735700263369123019464781851050553932138508577494518368) (37830306733708373490485121831114318994845825279868523077391804044791595192465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F01LogH3 = N3.frac (234333828179018681572914950916812099399555177600471) (1639621032218614412062382239087975750568201718340397) := rfl
  have hInt19 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1639621032218614412062382239087975750568201718340397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7566061346741674698097024366222863798969165055973704615478360808958319038493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588800274071050690225 : Int) * (234333828179018681572914950916812099399555177600471 : Int) * (7566061346741674698097024366222863798969165055973704615478360808958319038493 : Int) = (606643478613962064142266808101064810059945175469187690755539923835095975 : Int) * 4614518353978320083656369 * 1639621032218614412062382239087975750568201718340397 := rfl
  have hBridge23 : ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH3) = N3.frac (606643478613962064142266808101064810059945175469187690755539923835095975) (7566061346741674698097024366222863798969165055973704615478360808958319038493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7566061346741674698097024366222863798969165055973704615478360808958319038493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37830306733708373490485121831114318994845825279868523077391804044791595192465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7566061346741674698097024366222863798969165055973704615478360808958319038493 + (606643478613962064142266808101064810059945175469187690755539923835095975 : Int) * 5) * (37830306733708373490485121831114318994845825279868523077391804044791595192465 : Int) = (7569094564134744508417735700263369123019464781851050553932138508577494518368 : Int) * 5 * 7566061346741674698097024366222863798969165055973704615478360808958319038493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH3)) = N3.frac (7569094564134744508417735700263369123019464781851050553932138508577494518368) (37830306733708373490485121831114318994845825279868523077391804044791595192465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37830306733708373490485121831114318994845825279868523077391804044791595192465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37830306733708373490485121831114318994845825279868523077391804044791595192465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7569094564134744508417735700263369123019464781851050553932138508577494518368 : Int) * 37830306733708373490485121831114318994845825279868523077391804044791595192465 = (7569094564134744508417735700263369123019464781851050553932138508577494518368 : Int) * 37830306733708373490485121831114318994845825279868523077391804044791595192465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH3)) = q11EdgeS000G006082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 2 3 q11EdgeS000G006082F01LogH3 q11EdgeS000G006082F01LogH2 q11EdgeS000G006082F01LogH3_exact hBridge32
theorem q11EdgeS000G006082F01LogH1_exact : hsum (q11EdgeS000G006082F01LogY ^ 2) 1 5 = q11EdgeS000G006082F01LogH1 := by
  have hBridge1 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt2 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge6 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge8 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogH1 = N3.frac (34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597) (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F01LogH2 = N3.frac (7569094564134744508417735700263369123019464781851050553932138508577494518368) (37830306733708373490485121831114318994845825279868523077391804044791595192465) := rfl
  have hInt19 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37830306733708373490485121831114318994845825279868523077391804044791595192465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34913728951865384414017988202924365388493934926415475994392190071150767571236227993123114863895611917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588800274071050690225 : Int) * (7569094564134744508417735700263369123019464781851050553932138508577494518368 : Int) * (34913728951865384414017988202924365388493934926415475994392190071150767571236227993123114863895611917 : Int) = (3918974816420345309894379722905700060394253245012767162013593628681923237645861900252640068110560 : Int) * 4614518353978320083656369 * 37830306733708373490485121831114318994845825279868523077391804044791595192465 := rfl
  have hBridge23 : ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH2) = N3.frac (3918974816420345309894379722905700060394253245012767162013593628681923237645861900252640068110560) (34913728951865384414017988202924365388493934926415475994392190071150767571236227993123114863895611917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34913728951865384414017988202924365388493934926415475994392190071150767571236227993123114863895611917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34913728951865384414017988202924365388493934926415475994392190071150767571236227993123114863895611917 + (3918974816420345309894379722905700060394253245012767162013593628681923237645861900252640068110560 : Int) * 3) * (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 : Int) = (34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597 : Int) * 3 * 34913728951865384414017988202924365388493934926415475994392190071150767571236227993123114863895611917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH2)) = N3.frac (34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597) (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597 : Int) * 104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 = (34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597 : Int) * 104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH2)) = q11EdgeS000G006082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 1 4 q11EdgeS000G006082F01LogH2 q11EdgeS000G006082F01LogH1 q11EdgeS000G006082F01LogH2_exact hBridge32
theorem q11EdgeS000G006082F01LogH0_exact : hsum (q11EdgeS000G006082F01LogY ^ 2) 0 6 = q11EdgeS000G006082F01LogH0 := by
  have hBridge1 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt2 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge6 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge8 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F01LogH0 = N3.frac (161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148) (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F01LogH1 = N3.frac (34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597) (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751) := rfl
  have hInt19 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2588800274071050690225 : Int) * (34925485876314645449947671342093082488675117686150514295878230852036813340949165578823872784099943597 : Int) * (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) = (30138369136222654709664343131522485806391304056635641757264860021449678003241720235171512310744108210772012991983473079775 : Int) * 4614518353978320083656369 * 104741186855596153242053964608773096165481804779246427983176570213452302713708683979369344591686835751 := rfl
  have hBridge23 : ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH1) = N3.frac (30138369136222654709664343131522485806391304056635641757264860021449678003241720235171512310744108210772012991983473079775) (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 + (30138369136222654709664343131522485806391304056635641757264860021449678003241720235171512310744108210772012991983473079775 : Int) * 1) * (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) = (161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148 : Int) * 1 * 161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH1)) = N3.frac (161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148) (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148 : Int) * 161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 = (161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148 : Int) * 161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F01LogY ^ 2) * q11EdgeS000G006082F01LogH1)) = q11EdgeS000G006082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 0 5 q11EdgeS000G006082F01LogH1 q11EdgeS000G006082F01LogH0 q11EdgeS000G006082F01LogH1_exact hBridge32
theorem q11EdgeS000G006082F01LogP0_exact : (q11EdgeS000G006082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F01LogP0 := by
  have hBridge1 : q11EdgeS000G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082F01LogP1_exact : (q11EdgeS000G006082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F01LogP1 := by
  have hBridge1 : q11EdgeS000G006082F01LogP1 = N3.frac (2588800274071050690225) (4614518353978320083656369) := rfl
  have hBridge2 : q11EdgeS000G006082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt4 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge8 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge10 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2588800274071050690225 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 1 * 4614518353978320083656369 := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogP0 * (q11EdgeS000G006082F01LogY ^ 2)) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2588800274071050690225 : Int) * 4614518353978320083656369 = (2588800274071050690225 : Int) * 4614518353978320083656369 := rfl
  have hBridge19 : (q11EdgeS000G006082F01LogP0 * (q11EdgeS000G006082F01LogY ^ 2)) = q11EdgeS000G006082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 0 q11EdgeS000G006082F01LogP0 q11EdgeS000G006082F01LogP1 q11EdgeS000G006082F01LogP0_exact hBridge19
theorem q11EdgeS000G006082F01LogP2_exact : (q11EdgeS000G006082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F01LogP2 := by
  have hBridge1 : q11EdgeS000G006082F01LogP2 = N3.frac (6701886859030347168649786443881448910550625) (21293779639202784572238730377765918838548074264161) := rfl
  have hBridge2 : q11EdgeS000G006082F01LogP1 = N3.frac (2588800274071050690225) (4614518353978320083656369) := rfl
  have hBridge3 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt4 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge8 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge10 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge9.trans hBridge8
  have hInt11 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21293779639202784572238730377765918838548074264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2588800274071050690225 : Int) * (2588800274071050690225 : Int) * (21293779639202784572238730377765918838548074264161 : Int) = (6701886859030347168649786443881448910550625 : Int) * 4614518353978320083656369 * 4614518353978320083656369 := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogP1 * (q11EdgeS000G006082F01LogY ^ 2)) = N3.frac (6701886859030347168649786443881448910550625) (21293779639202784572238730377765918838548074264161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21293779639202784572238730377765918838548074264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21293779639202784572238730377765918838548074264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6701886859030347168649786443881448910550625 : Int) * 21293779639202784572238730377765918838548074264161 = (6701886859030347168649786443881448910550625 : Int) * 21293779639202784572238730377765918838548074264161 := rfl
  have hBridge19 : (q11EdgeS000G006082F01LogP1 * (q11EdgeS000G006082F01LogY ^ 2)) = q11EdgeS000G006082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 1 q11EdgeS000G006082F01LogP1 q11EdgeS000G006082F01LogP2 q11EdgeS000G006082F01LogP1_exact hBridge19
theorem q11EdgeS000G006082F01LogP3_exact : (q11EdgeS000G006082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F01LogP3 := by
  have hBridge1 : q11EdgeS000G006082F01LogP3 = N3.frac (17349846537450935811659654796515722371287084664038946191055140625) (98260536970671099975286030730167062324274870856801358642576114402056091409) := rfl
  have hBridge2 : q11EdgeS000G006082F01LogP2 = N3.frac (6701886859030347168649786443881448910550625) (21293779639202784572238730377765918838548074264161) := rfl
  have hBridge3 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt4 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge8 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge10 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge9.trans hBridge8
  have hInt11 : (21293779639202784572238730377765918838548074264161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98260536970671099975286030730167062324274870856801358642576114402056091409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6701886859030347168649786443881448910550625 : Int) * (2588800274071050690225 : Int) * (98260536970671099975286030730167062324274870856801358642576114402056091409 : Int) = (17349846537450935811659654796515722371287084664038946191055140625 : Int) * 21293779639202784572238730377765918838548074264161 * 4614518353978320083656369 := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogP2 * (q11EdgeS000G006082F01LogY ^ 2)) = N3.frac (17349846537450935811659654796515722371287084664038946191055140625) (98260536970671099975286030730167062324274870856801358642576114402056091409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98260536970671099975286030730167062324274870856801358642576114402056091409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98260536970671099975286030730167062324274870856801358642576114402056091409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17349846537450935811659654796515722371287084664038946191055140625 : Int) * 98260536970671099975286030730167062324274870856801358642576114402056091409 = (17349846537450935811659654796515722371287084664038946191055140625 : Int) * 98260536970671099975286030730167062324274870856801358642576114402056091409 := rfl
  have hBridge19 : (q11EdgeS000G006082F01LogP2 * (q11EdgeS000G006082F01LogY ^ 2)) = q11EdgeS000G006082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 2 q11EdgeS000G006082F01LogP2 q11EdgeS000G006082F01LogP3 q11EdgeS000G006082F01LogP2_exact hBridge19
theorem q11EdgeS000G006082F01LogP4_exact : (q11EdgeS000G006082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F01LogP4 := by
  have hBridge1 : q11EdgeS000G006082F01LogP4 = N3.frac (44915287471243652462564642033455905396173608510469642933082783762264633712440687890625) (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921) := rfl
  have hBridge2 : q11EdgeS000G006082F01LogP3 = N3.frac (17349846537450935811659654796515722371287084664038946191055140625) (98260536970671099975286030730167062324274870856801358642576114402056091409) := rfl
  have hBridge3 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt4 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge8 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge10 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge9.trans hBridge8
  have hInt11 : (98260536970671099975286030730167062324274870856801358642576114402056091409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17349846537450935811659654796515722371287084664038946191055140625 : Int) * (2588800274071050690225 : Int) * (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 : Int) = (44915287471243652462564642033455905396173608510469642933082783762264633712440687890625 : Int) * 98260536970671099975286030730167062324274870856801358642576114402056091409 * 4614518353978320083656369 := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogP3 * (q11EdgeS000G006082F01LogY ^ 2)) = N3.frac (44915287471243652462564642033455905396173608510469642933082783762264633712440687890625) (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44915287471243652462564642033455905396173608510469642933082783762264633712440687890625 : Int) * 453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 = (44915287471243652462564642033455905396173608510469642933082783762264633712440687890625 : Int) * 453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 := rfl
  have hBridge19 : (q11EdgeS000G006082F01LogP3 * (q11EdgeS000G006082F01LogY ^ 2)) = q11EdgeS000G006082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 3 q11EdgeS000G006082F01LogP3 q11EdgeS000G006082F01LogP4 q11EdgeS000G006082F01LogP3_exact hBridge19
theorem q11EdgeS000G006082F01LogP5_exact : (q11EdgeS000G006082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F01LogP5 := by
  have hBridge1 : q11EdgeS000G006082F01LogP5 = N3.frac (116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625) (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849) := rfl
  have hBridge2 : q11EdgeS000G006082F01LogP4 = N3.frac (44915287471243652462564642033455905396173608510469642933082783762264633712440687890625) (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921) := rfl
  have hBridge3 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt4 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge8 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge10 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge9.trans hBridge8
  have hInt11 : (453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44915287471243652462564642033455905396173608510469642933082783762264633712440687890625 : Int) * (2588800274071050690225 : Int) * (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 : Int) = (116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625 : Int) * 453425051322927070311921924713303446603817336706694493433664806118841137288782181728871621609033921 * 4614518353978320083656369 := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogP4 * (q11EdgeS000G006082F01LogY ^ 2)) = N3.frac (116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625) (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625 : Int) * 2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 = (116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625 : Int) * 2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 := rfl
  have hBridge19 : (q11EdgeS000G006082F01LogP4 * (q11EdgeS000G006082F01LogY ^ 2)) = q11EdgeS000G006082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 4 q11EdgeS000G006082F01LogP4 q11EdgeS000G006082F01LogP5 q11EdgeS000G006082F01LogP4_exact hBridge19
theorem q11EdgeS000G006082F01LogP6_exact : (q11EdgeS000G006082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F01LogP6 := by
  have hBridge1 : q11EdgeS000G006082F01LogP6 = N3.frac (301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625) (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281) := rfl
  have hBridge2 : q11EdgeS000G006082F01LogP5 = N3.frac (116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625) (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849) := rfl
  have hBridge3 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hInt4 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge8 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge10 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge9.trans hBridge8
  have hInt11 : (2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116276708515535596792334276385537803846689405883972980452444676537738259888649414554374197075252705556640625 : Int) * (2588800274071050690225 : Int) * (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 : Int) = (301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625 : Int) * 2092338221483208729777024575034907629100075280980401232821317520834081393187402743030852785334769859242144509546435428692849 * 4614518353978320083656369 := rfl
  have hBridge15 : (q11EdgeS000G006082F01LogP5 * (q11EdgeS000G006082F01LogY ^ 2)) = N3.frac (301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625) (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625 : Int) * 9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 = (301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625 : Int) * 9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 := rfl
  have hBridge19 : (q11EdgeS000G006082F01LogP5 * (q11EdgeS000G006082F01LogY ^ 2)) = q11EdgeS000G006082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01LogY ^ 2) 5 q11EdgeS000G006082F01LogP5 q11EdgeS000G006082F01LogP6 q11EdgeS000G006082F01LogP5_exact hBridge19
def q11EdgeS000G006082F01LogPositive : QI := ⟨((749099601843 : Rat) / 274877906944), ((1498199203687 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082F01LogPositive_exact : logPos q11EdgeS000G006082F01LogArgument q11EdgeS000G006082F01LogK = q11EdgeS000G006082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082F01LogArgument q11EdgeS000G006082F01LogK q11EdgeS000G006082F01LogDown q11EdgeS000G006082F01LogUp q11EdgeS000G006082F01LogY q11EdgeS000G006082F01LogH0 q11EdgeS000G006082F01LogP6 q11EdgeS000G006082F01LogPositive
    q11EdgeS000G006082F01LogDown_exact q11EdgeS000G006082F01LogUp_exact q11EdgeS000G006082F01LogY_exact q11EdgeS000G006082F01LogH0_exact q11EdgeS000G006082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F01LogDown = N3.frac (1048631373511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082F01LogUp = N3.frac (131078921689) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G006082F01LogY = N3.frac (-50880254265) (2148143001287) := rfl
  have hBridge7 : q11EdgeS000G006082F01LogH0 = N3.frac (161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148) (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373) := rfl
  have hBridge8 : q11EdgeS000G006082F01LogP6 = N3.frac (301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625) (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048631373511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048631373510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148143001287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148143001286 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50880254265 : Int) * 1 < (0 : Int) * 2148143001287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50880254264 rfl
  have hBridge16 : q11EdgeS000G006082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082F01LogY) = N3.frac (50880254265) (2148143001287) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50880254265) (2148143001287))
  have hInt18 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50880254265 : Int) * (161140181423343294847540556620819409926512187939547530568998713964245716953433252933610835983088023269855899248067511482429148 : Int) * (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 : Int) = (-8198853403127936448225727930766920769708205086985644804403514692958828197527905073968176499378729863846504863651897294111802130087316220 : Int) * 2148143001287 * 161110043054207072192830892277687887440705796635490894927241449104224267275430011213375664470777279161645127235075528009349373 := rfl
  have hBridge22 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0) = N3.frac (-8198853403127936448225727930766920769708205086985644804403514692958828197527905073968176499378729863846504863651897294111802130087316220) (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8198853403127936448225727930766920769708205086985644804403514692958828197527905073968176499378729863846504863651897294111802130087316220 : Int) * (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 : Int) = (-16397706806255872896451455861533841539416410173971289608807029385917656395055810147936352998757459727693009727303794588223604260174632440 : Int) * 1 * 346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) = N3.frac (-16397706806255872896451455861533841539416410173971289608807029385917656395055810147936352998757459727693009727303794588223604260174632440) (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20740606650605548877521624902063720758525105975061446963852736688869856087530934636649522773767312988334408963700415921535617055522666111333492603361887742996647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50880254265 : Int) * (301017174873098226629868435094124642561786167116464406373136879117134805596651980513782481834074650259399453515629259238525390625 : Int) * (20740606650605548877521624902063720758525105975061446963852736688869856087530934636649522773767312988334408963700415921535617055522666111333492603361887742996647 : Int) = (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625 : Int) * 2148143001287 * 9655133125764622068764768592949102354638220660655299471957577437098207114696527223762613679249858684054013553717280682850944660897109891082163605281 := rfl
  have hBridge32 : ((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) = N3.frac (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625) (20740606650605548877521624902063720758525105975061446963852736688869856087530934636649522773767312988334408963700415921535617055522666111333492603361887742996647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148143001287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50880254265 : Int) * (-50880254265 : Int) * (4614518353978320083656369 : Int) = (2588800274071050690225 : Int) * 2148143001287 * 2148143001287 := rfl
  have hBridge37 : (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) = N3.frac (2588800274071050690225) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082F01LogY ^ 2) = (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogY) := pow_two q11EdgeS000G006082F01LogY
  have hBridge39 : (q11EdgeS000G006082F01LogY ^ 2) = N3.frac (2588800274071050690225) (4614518353978320083656369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614518353978320083656369 - (2588800274071050690225 : Int) * 1) * (4614518353978320083656369 : Int) = (4611929553704249032966144 : Int) * 1 * 4614518353978320083656369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2)) = N3.frac (4611929553704249032966144) (4614518353978320083656369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20740606650605548877521624902063720758525105975061446963852736688869856087530934636649522773767312988334408963700415921535617055522666111333492603361887742996647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614518353978320083656369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20728970920923122358503737551022461301368235140462970347318166205976570813334290518753622301651428193241131976249696265085652433663129094581084829315660588777472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4611929553704249032966144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625 : Int) * 4614518353978320083656369 * (20728970920923122358503737551022461301368235140462970347318166205976570813334290518753622301651428193241131976249696265085652433663129094581084829315660588777472 : Int) = (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625 : Int) * 20740606650605548877521624902063720758525105975061446963852736688869856087530934636649522773767312988334408963700415921535617055522666111333492603361887742996647 * (4611929553704249032966144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))) = N3.frac (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625) (20728970920923122358503737551022461301368235140462970347318166205976570813334290518753622301651428193241131976249696265085652433663129094581084829315660588777472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20728970920923122358503737551022461301368235140462970347318166205976570813334290518753622301651428193241131976249696265085652433663129094581084829315660588777472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625 : Int) * (10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 : Int) = (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625 : Int) * 1 * 20728970920923122358503737551022461301368235140462970347318166205976570813334290518753622301651428193241131976249696265085652433663129094581084829315660588777472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2)))) = N3.frac (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625) (10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G006082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G006082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G006082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((131078921689 : Int) * 1099511627776 - (1048631373511 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G006082F01LogUp - q11EdgeS000G006082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048631373511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048631373511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048631373511 : Int) = (1 : Int) * 1099511627776 * (1048631373511 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082F01LogUp - q11EdgeS000G006082F01LogDown) / q11EdgeS000G006082F01LogDown) = N3.frac (1) (1048631373511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16397706806255872896451455861533841539416410173971289608807029385917656395055810147936352998757459727693009727303794588223604260174632440 : Int) * 10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 - (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625 : Int) * 346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051) * (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) = (-37812534316374387327241436037440614826901461984508281963913790125453506946783065023674716077689230247650686067225352622077779194050748149023925596800679521508805 : Int) * 346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 * 10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) = N3.frac (-37812534316374387327241436037440614826901461984508281963913790125453506946783065023674716077689230247650686067225352622077779194050748149023925596800679521508805) (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37812534316374387327241436037440614826901461984508281963913790125453506946783065023674716077689230247650686067225352622077779194050748149023925596800679521508805 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672) * (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 : Int) = (1037070531437233318436904515846057359752490520524857831058895931115127113655321223934988264209794098976694418541232749450694514774272583800011873548195047002558653841810202287223 : Int) * 798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) + ((q11EdgeS000G006082F01LogK : Rat) * L2.lo)) = N3.frac (1037070531437233318436904515846057359752490520524857831058895931115127113655321223934988264209794098976694418541232749450694514774272583800011873548195047002558653841810202287223) (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16397706806255872896451455861533841539416410173971289608807029385917656395055810147936352998757459727693009727303794588223604260174632440 : Int) * 10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 + (15315830395675206879248300021086711021145921155445490864087490875128387627038997801257078012620461746189192401077264861529772158658447265625 : Int) * 346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051) * (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) = (-37812534316374387324882798156506632967497223781260928466657318267514901353713591428904944383125224586257096053281801513164643564284849360348340684367278642602555 : Int) * 346087411423942168092288833342242649951924383238141677771566009974455375174980682561412864434863396964024206835174128716129994712371643051 * 10364485460461561179251868775511230650684117570231485173659083102988285406667145259376811150825714096620565988124848132542826216831564547290542414657830294388736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) = N3.frac (-37812534316374387324882798156506632967497223781260928466657318267514901353713591428904944383125224586257096053281801513164643564284849360348340684367278642602555) (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048631373511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37812534316374387324882798156506632967497223781260928466657318267514901353713591428904944383125224586257096053281801513164643564284849360348340684367278642602555 : Int) * 1048631373511 + (1 : Int) * 798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672) * (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) = (-37812534315613333058707756413990554760013869384158904173141650255563056913882297665429512800900315394934769109441571288827024341090700089321504648014341344633403 : Int) * 798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 * 1048631373511 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) + ((q11EdgeS000G006082F01LogUp - q11EdgeS000G006082F01LogDown) / q11EdgeS000G006082F01LogDown)) = N3.frac (-37812534315613333058707756413990554760013869384158904173141650255563056913882297665429512800900315394934769109441571288827024341090700089321504648014341344633403) (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37812534315613333058707756413990554760013869384158904173141650255563056913882297665429512800900315394934769109441571288827024341090700089321504648014341344633403 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672) * (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 : Int) = (1037070531437596217393072662525588562502742847577549689746860774903999712048946371255719234202451949047935785305414888501659771072958850357955986051041984209514033835112839259017 : Int) * 798065380455540210802393895714364760102677052907824358371749398930097976313370184972014458613579985439783581085613306205797618696030470141371765928652932667932672 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) + ((q11EdgeS000G006082F01LogUp - q11EdgeS000G006082F01LogDown) / q11EdgeS000G006082F01LogDown)) + ((q11EdgeS000G006082F01LogK : Rat) * L2.hi)) = N3.frac (1037070531437596217393072662525588562502742847577549689746860774903999712048946371255719234202451949047935785305414888501659771072958850357955986051041984209514033835112839259017) (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996398407372 : Int) * 380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 ≤ (1037070531437233318436904515846057359752490520524857831058895931115127113655321223934988264209794098976694418541232749450694514774272583800011873548195047002558653841810202287223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174010507093188239803528042662853903081127499072341969414419395389345893460152395751662332712872345897658472179074065738944202647194852633699692336907299932051523268399016706048 rfl
  have hInt115 : (1037070531437233318436904515846057359752490520524857831058895931115127113655321223934988264209794098976694418541232749450694514774272583800011873548195047002558653841810202287223 : Int) * 1099511627776 < ((2996398407372 : Int)+1) * 380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206536720983527330075237967485368428968565156923896909966640918278951862884342512090980670089776191471012745303308377787227299798040623927547067997418935203948476731600983293951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) + ((q11EdgeS000G006082F01LogK : Rat) * L2.lo))) = N3.frac (2996398407372) 1099511627776 := root129_rdn_cert (2996398407372 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996398407374 : Int)-1) * 380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 < (1037070531437596217393072662525588562502742847577549689746860774903999712048946371255719234202451949047935785305414888501659771072958850357955986051041984209514033835112839259017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192474901031122901097244189027655683468580911623296144998233017378556649300371454711662830365376544401916895969076399202346493663323138113362294598149910232857878318819355656191 rfl
  have hInt119 : (1037070531437596217393072662525588562502742847577549689746860774903999712048946371255719234202451949047935785305414888501659771072958850357955986051041984209514033835112839259017 : Int) * 1099511627776 ≤ (2996398407374 : Int) * 380547228076715569878766010148222332049692655996238879381060313668297756344494907842643002802648537368671217482382443526171502445235476561246760334326235136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188072327045592668781521821120566648581111744372942734382827296289741107044123453130980172437271992966754321513306044323825008781912338447884465736176324903142121681180644343808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) + ((q11EdgeS000G006082F01LogUp - q11EdgeS000G006082F01LogDown) / q11EdgeS000G006082F01LogDown)) + ((q11EdgeS000G006082F01LogK : Rat) * L2.hi))) = N3.frac (2996398407374) 1099511627776 := root129_rup_cert (2996398407374 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082F01LogPositive.lo = N3.frac (749099601843) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G006082F01LogPositive.hi = N3.frac (1498199203687) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996398407372 : Int) * 274877906944 = (749099601843 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) + ((q11EdgeS000G006082F01LogK : Rat) * L2.lo))) = q11EdgeS000G006082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996398407374 : Int) * 549755813888 = (1498199203687 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082F01LogY * q11EdgeS000G006082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F01LogY) * q11EdgeS000G006082F01LogP6) / ((1 : Rat) - (q11EdgeS000G006082F01LogY ^ 2))))) + ((q11EdgeS000G006082F01LogUp - q11EdgeS000G006082F01LogDown) / q11EdgeS000G006082F01LogDown)) + ((q11EdgeS000G006082F01LogK : Rat) * L2.hi))) = q11EdgeS000G006082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082F01LogValue : QI := ⟨((749099601843 : Rat) / 274877906944), ((1498199203687 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082F01LogValue_exact : logI q11EdgeS000G006082F01LogArgument = q11EdgeS000G006082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082F01LogArgument q11EdgeS000G006082F01LogK q11EdgeS000G006082F01LogPositive q11EdgeS000G006082F01LogValue q11EdgeS000G006082F01LogK_exact q11EdgeS000G006082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F01LogArgument = N3.frac (381508835426289895393738746165463029315901481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (381508835426289895393738746165463029315901481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381508835426289895393738746165463029315901480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F01LogPositive.lo = N3.frac (749099601843) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G006082F01LogPositive.hi = N3.frac (1498199203687) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G006082F01LogValue.lo = N3.frac (749099601843) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G006082F01LogValue.hi = N3.frac (1498199203687) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749099601843 : Int) * 274877906944 = (749099601843 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G006082F01LogPositive.lo = q11EdgeS000G006082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1498199203687 : Int) * 549755813888 = (1498199203687 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G006082F01LogPositive.hi = q11EdgeS000G006082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082F01AtanMagnitude : Rat := ((19532167746400800367309 : Rat) / 57083734550000000000)
def q11EdgeS000G006082F01AtanReduced : Rat := ((57083734550000000000 : Rat) / 19532167746400800367309)
def q11EdgeS000G006082F01AtanRatio : Rat := ((57083734550000000000 : Rat) / 19532167746400800367309)
def q11EdgeS000G006082F01AtanDown : Rat := ((1606688789 : Rat) / 549755813888)
def q11EdgeS000G006082F01AtanUp : Rat := ((3213377579 : Rat) / 1099511627776)
def q11EdgeS000G006082F01AtanIndex : Nat := 0
theorem q11EdgeS000G006082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082F01AtanArgument = q11EdgeS000G006082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082F01AtanArgument = N3.frac (19532167746400800367309) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (19532167746400800367309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532167746400800367309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082F01AtanMagnitude = N3.frac (19532167746400800367309) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532167746400800367309 : Int) * 57083734550000000000 = (19532167746400800367309 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082F01AtanArgument = q11EdgeS000G006082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082F01AtanMagnitude = q11EdgeS000G006082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G006082F01AtanMagnitude = N3.frac (19532167746400800367309) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (19532167746400800367309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19475084011850800367308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (19532167746400800367309 : Int) = (57083734550000000000 : Int) * 1 * (19532167746400800367309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082F01AtanMagnitude) = N3.frac (57083734550000000000) (19532167746400800367309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082F01AtanReduced = N3.frac (57083734550000000000) (19532167746400800367309) := rfl
  have hInt14 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 19532167746400800367309 = (57083734550000000000 : Int) * 19532167746400800367309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082F01AtanMagnitude) = q11EdgeS000G006082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082F01AtanIndex_exact : atIdx q11EdgeS000G006082F01AtanReduced = q11EdgeS000G006082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G006082F01AtanReduced = N3.frac (57083734550000000000) (19532167746400800367309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19532167746400800367309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19532167746400800367308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 19532167746400800367309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19075497870000800367308 rfl
  have hBridge13 : q11EdgeS000G006082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082F01AtanIndex]
theorem q11EdgeS000G006082F01AtanRatio_exact : (q11EdgeS000G006082F01AtanReduced - (q11EdgeS000G006082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082F01AtanReduced * ((q11EdgeS000G006082F01AtanIndex : Rat) / 4)) = q11EdgeS000G006082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G006082F01AtanReduced = N3.frac (57083734550000000000) (19532167746400800367309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 19532167746400800367309) * (19532167746400800367309 : Int) = (57083734550000000000 : Int) * 19532167746400800367309 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082F01AtanReduced - ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (19532167746400800367309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19532167746400800367309 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082F01AtanReduced * ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082F01AtanReduced * ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (19532167746400800367309 : Int) = (57083734550000000000 : Int) * 19532167746400800367309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F01AtanReduced - ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F01AtanReduced * ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (19532167746400800367309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082F01AtanRatio = N3.frac (57083734550000000000) (19532167746400800367309) := rfl
  have hInt35 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19532167746400800367309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 19532167746400800367309 = (57083734550000000000 : Int) * 19532167746400800367309 := rfl
  have hBridge38 : ((q11EdgeS000G006082F01AtanReduced - ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F01AtanReduced * ((q11EdgeS000G006082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082F01AtanDown_exact : rdn q11EdgeS000G006082F01AtanRatio = q11EdgeS000G006082F01AtanDown := by
  have hBridge1 : q11EdgeS000G006082F01AtanRatio = N3.frac (57083734550000000000) (19532167746400800367309) := rfl
  have hInt2 : 0 < (19532167746400800367309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3213377578 : Int) * 19532167746400800367309 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8584468759235095202398 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((3213377578 : Int)+1) * 19532167746400800367309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10947698987165705164910 rfl
  have hBridge5 : (rdn q11EdgeS000G006082F01AtanRatio) = N3.frac (3213377578) 1099511627776 := root129_rdn_cert (3213377578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3213377578 : Int) * 549755813888 = (1606688789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082F01AtanRatio) = q11EdgeS000G006082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082F01AtanUp_exact : rup q11EdgeS000G006082F01AtanRatio = q11EdgeS000G006082F01AtanUp := by
  have hBridge1 : q11EdgeS000G006082F01AtanRatio = N3.frac (57083734550000000000) (19532167746400800367309) := rfl
  have hInt2 : 0 < (19532167746400800367309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3213377579 : Int)-1) * 19532167746400800367309 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8584468759235095202397 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (3213377579 : Int) * 19532167746400800367309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10947698987165705164911 rfl
  have hBridge5 : (rup q11EdgeS000G006082F01AtanRatio) = N3.frac (3213377579) 1099511627776 := root129_rup_cert (3213377579 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F01AtanUp = N3.frac (3213377579) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3213377579 : Int) * 1099511627776 = (3213377579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082F01AtanRatio) = q11EdgeS000G006082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082F01AtanH0 : Rat := ((8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G006082F01AtanH1 : Rat := ((9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G006082F01AtanH2 : Rat := ((19131524153334308525916333792566122832792254309094996617729383217580887117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G006082F01AtanH3 : Rat := ((9042981306386233574443973581400527646624832582799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G006082F01AtanH4 : Rat := ((3324522770900447945863295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G006082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F01AtanP1 : Rat := ((2581448864698286521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G006082F01AtanP2 : Rat := ((6663878241052072389251528353410283441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G006082F01AtanP3 : Rat := ((17202460919851486787390974686705374242523186333639798761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G006082F01AtanP4 : Rat := ((44407273211567262204382995674293054621834900586449309543524137847958800481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G006082F01AtanP5 : Rat := ((114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G006082F01AtanP6 : Rat := ((295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G006082F01AtanH6_exact : hsum (-q11EdgeS000G006082F01AtanDown ^ 2) 6 0 = q11EdgeS000G006082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge8 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (-2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082F01AtanH5_exact : hsum (-q11EdgeS000G006082F01AtanDown ^ 2) 5 1 = q11EdgeS000G006082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge8 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (-2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2581448864698286521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH6)) = q11EdgeS000G006082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F01AtanDown ^ 2) 5 0 q11EdgeS000G006082F01AtanH6 q11EdgeS000G006082F01AtanH5 q11EdgeS000G006082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_979f56c9d042691d : q11EdgeS000G006082F01AtanH4 = N3.frac (3324522770900447945863295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanH4_exact : hsum (-q11EdgeS000G006082F01AtanDown ^ 2) 4 2 = q11EdgeS000G006082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge8 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (-2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F01AtanH4 = N3.frac (3324522770900447945863295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_979f56c9d042691d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2581448864698286521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2581448864698286521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH5) = N3.frac (-2581448864698286521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2581448864698286521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324522770900447945863295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH5)) = N3.frac (3324522770900447945863295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324522770900447945863295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324522770900447945863295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH5)) = q11EdgeS000G006082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F01AtanDown ^ 2) 4 1 q11EdgeS000G006082F01AtanH5 q11EdgeS000G006082F01AtanH4 q11EdgeS000G006082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_74a4313c806cd6ef : q11EdgeS000G006082F01AtanH3 = N3.frac (9042981306386233574443973581400527646624832582799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanH3_exact : hsum (-q11EdgeS000G006082F01AtanDown ^ 2) 3 3 = q11EdgeS000G006082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge8 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (-2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F01AtanH3 = N3.frac (9042981306386233574443973581400527646624832582799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74a4313c806cd6ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F01AtanH4 = N3.frac (3324522770900447945863295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_979f56c9d042691d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2581448864698286521 : Int) * (3324522770900447945863295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8582085532604563046617290210505356607146695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH4) = N3.frac (-8582085532604563046617290210505356607146695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8582085532604563046617290210505356607146695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042981306386233574443973581400527646624832582799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH4)) = N3.frac (9042981306386233574443973581400527646624832582799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042981306386233574443973581400527646624832582799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042981306386233574443973581400527646624832582799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH4)) = q11EdgeS000G006082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F01AtanDown ^ 2) 3 2 q11EdgeS000G006082F01AtanH4 q11EdgeS000G006082F01AtanH3 q11EdgeS000G006082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6865f8d9a48c6eb5 : q11EdgeS000G006082F01AtanH2 = N3.frac (19131524153334308525916333792566122832792254309094996617729383217580887117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanH2_exact : hsum (-q11EdgeS000G006082F01AtanDown ^ 2) 2 4 = q11EdgeS000G006082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge8 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (-2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F01AtanH2 = N3.frac (19131524153334308525916333792566122832792254309094996617729383217580887117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6865f8d9a48c6eb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F01AtanH3 = N3.frac (9042981306386233574443973581400527646624832582799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74a4313c806cd6ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2581448864698286521 : Int) * (9042981306386233574443973581400527646624832582799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-23343993826858570561891533158344280443952352262982636226786158152279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH3) = N3.frac (-23343993826858570561891533158344280443952352262982636226786158152279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-23343993826858570561891533158344280443952352262982636226786158152279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131524153334308525916333792566122832792254309094996617729383217580887117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH3)) = N3.frac (19131524153334308525916333792566122832792254309094996617729383217580887117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131524153334308525916333792566122832792254309094996617729383217580887117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131524153334308525916333792566122832792254309094996617729383217580887117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH3)) = q11EdgeS000G006082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F01AtanDown ^ 2) 2 3 q11EdgeS000G006082F01AtanH3 q11EdgeS000G006082F01AtanH2 q11EdgeS000G006082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27f7269d6cd81d25 : q11EdgeS000G006082F01AtanH1 = N3.frac (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanH1_exact : hsum (-q11EdgeS000G006082F01AtanDown ^ 2) 1 5 = q11EdgeS000G006082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge8 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (-2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F01AtanH1 = N3.frac (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27f7269d6cd81d25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F01AtanH2 = N3.frac (19131524153334308525916333792566122832792254309094996617729383217580887117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6865f8d9a48c6eb5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2581448864698286521 : Int) * (19131524153334308525916333792566122832792254309094996617729383217580887117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-49387051305572697998911519278367384492681760409581551864166562413145863802772228789023649957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH2) = N3.frac (-49387051305572697998911519278367384492681760409581551864166562413145863802772228789023649957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-49387051305572697998911519278367384492681760409581551864166562413145863802772228789023649957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH2)) = N3.frac (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH2)) = q11EdgeS000G006082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F01AtanDown ^ 2) 1 4 q11EdgeS000G006082F01AtanH2 q11EdgeS000G006082F01AtanH1 q11EdgeS000G006082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c55a3d2f6f55b941 : q11EdgeS000G006082F01AtanH0 = N3.frac (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanH0_exact : hsum (-q11EdgeS000G006082F01AtanDown ^ 2) 0 6 = q11EdgeS000G006082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge8 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (-2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F01AtanH0 = N3.frac (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c55a3d2f6f55b941
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F01AtanH1 = N3.frac (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27f7269d6cd81d25
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2581448864698286521 : Int) * (9636923372669987963107665426862880587170678112465894907857639962479242257560571584320121954520923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-24877224899563322769303269201737586214875460816788598700997145841222569522030733538282016510225852452499607543378883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH1) = N3.frac (-24877224899563322769303269201737586214875460816788598700997145841222569522030733538282016510225852452499607543378883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-24877224899563322769303269201737586214875460816788598700997145841222569522030733538282016510225852452499607543378883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH1)) = N3.frac (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F01AtanDown ^ 2)) * q11EdgeS000G006082F01AtanH1)) = q11EdgeS000G006082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F01AtanDown ^ 2) 0 5 q11EdgeS000G006082F01AtanH1 q11EdgeS000G006082F01AtanH0 q11EdgeS000G006082F01AtanH1_exact hBridge33
theorem q11EdgeS000G006082F01AtanP0_exact : (q11EdgeS000G006082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_caf325f3cf55b935 : q11EdgeS000G006082F01AtanP1 = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanP1_exact : (q11EdgeS000G006082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G006082F01AtanP1 = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_caf325f3cf55b935
  have hBridge2 : q11EdgeS000G006082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge10 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2581448864698286521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01AtanP0 * (q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2581448864698286521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2581448864698286521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F01AtanP0 * (q11EdgeS000G006082F01AtanDown ^ 2)) = q11EdgeS000G006082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01AtanDown ^ 2) 0 q11EdgeS000G006082F01AtanP0 q11EdgeS000G006082F01AtanP1 q11EdgeS000G006082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58d43df60484ef19 : q11EdgeS000G006082F01AtanP2 = N3.frac (6663878241052072389251528353410283441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanP2_exact : (q11EdgeS000G006082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G006082F01AtanP2 = N3.frac (6663878241052072389251528353410283441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58d43df60484ef19
  have hBridge2 : q11EdgeS000G006082F01AtanP1 = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_caf325f3cf55b935
  have hBridge3 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge10 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2581448864698286521 : Int) * (2581448864698286521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6663878241052072389251528353410283441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01AtanP1 * (q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (6663878241052072389251528353410283441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6663878241052072389251528353410283441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6663878241052072389251528353410283441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F01AtanP1 * (q11EdgeS000G006082F01AtanDown ^ 2)) = q11EdgeS000G006082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01AtanDown ^ 2) 1 q11EdgeS000G006082F01AtanP1 q11EdgeS000G006082F01AtanP2 q11EdgeS000G006082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6e94c3bc91945df : q11EdgeS000G006082F01AtanP3 = N3.frac (17202460919851486787390974686705374242523186333639798761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanP3_exact : (q11EdgeS000G006082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G006082F01AtanP3 = N3.frac (17202460919851486787390974686705374242523186333639798761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6e94c3bc91945df
  have hBridge2 : q11EdgeS000G006082F01AtanP2 = N3.frac (6663878241052072389251528353410283441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58d43df60484ef19
  have hBridge3 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge10 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6663878241052072389251528353410283441 : Int) * (2581448864698286521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (17202460919851486787390974686705374242523186333639798761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01AtanP2 * (q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (17202460919851486787390974686705374242523186333639798761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17202460919851486787390974686705374242523186333639798761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (17202460919851486787390974686705374242523186333639798761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F01AtanP2 * (q11EdgeS000G006082F01AtanDown ^ 2)) = q11EdgeS000G006082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01AtanDown ^ 2) 2 q11EdgeS000G006082F01AtanP2 q11EdgeS000G006082F01AtanP3 q11EdgeS000G006082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b59d3d9fe046e8d1 : q11EdgeS000G006082F01AtanP4 = N3.frac (44407273211567262204382995674293054621834900586449309543524137847958800481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanP4_exact : (q11EdgeS000G006082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G006082F01AtanP4 = N3.frac (44407273211567262204382995674293054621834900586449309543524137847958800481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b59d3d9fe046e8d1
  have hBridge2 : q11EdgeS000G006082F01AtanP3 = N3.frac (17202460919851486787390974686705374242523186333639798761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6e94c3bc91945df
  have hBridge3 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge10 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17202460919851486787390974686705374242523186333639798761 : Int) * (2581448864698286521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (44407273211567262204382995674293054621834900586449309543524137847958800481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01AtanP3 * (q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (44407273211567262204382995674293054621834900586449309543524137847958800481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44407273211567262204382995674293054621834900586449309543524137847958800481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (44407273211567262204382995674293054621834900586449309543524137847958800481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F01AtanP3 * (q11EdgeS000G006082F01AtanDown ^ 2)) = q11EdgeS000G006082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01AtanDown ^ 2) 3 q11EdgeS000G006082F01AtanP3 q11EdgeS000G006082F01AtanP4 q11EdgeS000G006082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64110f638c193b83 : q11EdgeS000G006082F01AtanP5 = N3.frac (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanP5_exact : (q11EdgeS000G006082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G006082F01AtanP5 = N3.frac (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_64110f638c193b83
  have hBridge2 : q11EdgeS000G006082F01AtanP4 = N3.frac (44407273211567262204382995674293054621834900586449309543524137847958800481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b59d3d9fe046e8d1
  have hBridge3 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge10 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44407273211567262204382995674293054621834900586449309543524137847958800481 : Int) * (2581448864698286521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01AtanP4 * (q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F01AtanP4 * (q11EdgeS000G006082F01AtanDown ^ 2)) = q11EdgeS000G006082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01AtanDown ^ 2) 4 q11EdgeS000G006082F01AtanP4 q11EdgeS000G006082F01AtanP5 q11EdgeS000G006082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c983da3f759da4a : q11EdgeS000G006082F01AtanP6 = N3.frac (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanP6_exact : (q11EdgeS000G006082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G006082F01AtanP6 = N3.frac (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c983da3f759da4a
  have hBridge2 : q11EdgeS000G006082F01AtanP5 = N3.frac (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_64110f638c193b83
  have hBridge3 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1606688789 : Int) * (1606688789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2581448864698286521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F01AtanDown ^ 2) = (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanDown) := pow_two q11EdgeS000G006082F01AtanDown
  have hBridge10 : (q11EdgeS000G006082F01AtanDown ^ 2) = N3.frac (2581448864698286521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114635105016346940995096420486514112857585799960786567281607292308192218517855681323210616601 : Int) * (2581448864698286521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F01AtanP5 * (q11EdgeS000G006082F01AtanDown ^ 2)) = N3.frac (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F01AtanP5 * (q11EdgeS000G006082F01AtanDown ^ 2)) = q11EdgeS000G006082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F01AtanDown ^ 2) 5 q11EdgeS000G006082F01AtanP5 q11EdgeS000G006082F01AtanP6 q11EdgeS000G006082F01AtanP5_exact hBridge19
def q11EdgeS000G006082F01AtanSeries : QI := ⟨((55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Rat) / (45045 * 2 ^ 507)), ((55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G006082F01AtanShifted : QI := ⟨((55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Rat) / (45045 * 2 ^ 507)), ((55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G006082F01AtanPositive : QI := ⟨((564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G006082F01AtanValue : QI := ⟨((430973864437 : Rat) / 274877906944), ((861947728875 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a2b124bac4885f92 : q11EdgeS000G006082F01AtanSeries.lo = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bfb9c992a40a801 : q11EdgeS000G006082F01AtanSeries.hi = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanSeries_exact : atser q11EdgeS000G006082F01AtanRatio = q11EdgeS000G006082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082F01AtanRatio q11EdgeS000G006082F01AtanDown q11EdgeS000G006082F01AtanUp q11EdgeS000G006082F01AtanH0 q11EdgeS000G006082F01AtanP6 q11EdgeS000G006082F01AtanSeries
    q11EdgeS000G006082F01AtanDown_exact q11EdgeS000G006082F01AtanUp_exact q11EdgeS000G006082F01AtanH0_exact q11EdgeS000G006082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F01AtanDown = N3.frac (1606688789) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082F01AtanUp = N3.frac (3213377579) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082F01AtanH0 = N3.frac (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c55a3d2f6f55b941
  have hBridge7 : q11EdgeS000G006082F01AtanP6 = N3.frac (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c983da3f759da4a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1606688789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1606688789 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1606688789 : Int) * (8737764016887540146792230629338646059828268105157600664485512548179690037477699394453689402666768666652825323522896137277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (14038867486860817427638491264460817108765101629842990065767823464079130340710409454580831542952803919567572602479535208574360887553 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanH0) = N3.frac (14038867486860817427638491264460817108765101629842990065767823464079130340710409454580831542952803919567572602479535208574360887553) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1606688789 : Int) * (295924661699017660928001237791836341477263724376028685369184301313704723820675916335853283148660409280577135121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (475458836340429368126022924938266565574295324351351309125076742995527351819021241179117428783795299959254838448648858469 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanP6) = N3.frac (475458836340429368126022924938266565574295324351351309125076742995527351819021241179117428783795299959254838448648858469) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (475458836340429368126022924938266565574295324351351309125076742995527351819021241179117428783795299959254838448648858469 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (475458836340429368126022924938266565574295324351351309125076742995527351819021241179117428783795299959254838448648858469 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanP6) / (13 : Rat)) = N3.frac (475458836340429368126022924938266565574295324351351309125076742995527351819021241179117428783795299959254838448648858469) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((14038867486860817427638491264460817108765101629842990065767823464079130340710409454580831542952803919567572602479535208574360887553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (475458836340429368126022924938266565574295324351351309125076742995527351819021241179117428783795299959254838448648858469 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanH0) - ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanP6) / (13 : Rat))) = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((14038867486860817427638491264460817108765101629842990065767823464079130340710409454580831542952803919567572602479535208574360887553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (475458836340429368126022924938266565574295324351351309125076742995527351819021241179117428783795299959254838448648858469 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (55158835494796744701171894838868668552743744970624159202574612303116904732752297432511507206096592633953353111725980874669920779126073035833623790684133901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanH0) + ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanP6) / (13 : Rat))) = N3.frac (55158835494796744701171894838868668552743744970624159202574612303116904732752297432511507206096592633953353111725980874669920779126073035833623790684133901) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3213377579 : Int) * 549755813888 - (1606688789 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G006082F01AtanUp - q11EdgeS000G006082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((55158835494796744701171894838868668552743744970624159202574612303116904732752297432511507206096592633953353111725980874669920779126073035833623790684133901 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanH0) + ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F01AtanUp - q11EdgeS000G006082F01AtanDown)) = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082F01AtanSeries.lo = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2b124bac4885f92
  have hBridge52 : q11EdgeS000G006082F01AtanSeries.hi = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bfb9c992a40a801
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanH0) - ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanP6) / (13 : Rat))) = q11EdgeS000G006082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanH0) + ((q11EdgeS000G006082F01AtanDown * q11EdgeS000G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F01AtanUp - q11EdgeS000G006082F01AtanDown)) = q11EdgeS000G006082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b55e6222cb96d95 : q11EdgeS000G006082F01AtanShifted.lo = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5279cd551a90d008 : q11EdgeS000G006082F01AtanShifted.hi = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanShifted_exact : atanS q11EdgeS000G006082F01AtanReduced = q11EdgeS000G006082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082F01AtanReduced q11EdgeS000G006082F01AtanRatio q11EdgeS000G006082F01AtanIndex q11EdgeS000G006082F01AtanSeries q11EdgeS000G006082F01AtanShifted
    q11EdgeS000G006082F01AtanIndex_exact q11EdgeS000G006082F01AtanRatio_exact q11EdgeS000G006082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F01AtanSeries.lo = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2b124bac4885f92
  have hBridge5 : q11EdgeS000G006082F01AtanSeries.hi = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bfb9c992a40a801
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082F01AtanSeries.lo) = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082F01AtanSeries.hi) = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082F01AtanShifted.lo = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b55e6222cb96d95
  have hBridge17 : q11EdgeS000G006082F01AtanShifted.hi = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5279cd551a90d008
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082F01AtanSeries.lo) = q11EdgeS000G006082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082F01AtanSeries.hi) = q11EdgeS000G006082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c4b8cd40e763c961 : q11EdgeS000G006082F01AtanPositive.lo = N3.frac (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db1288f9980f7cbe : q11EdgeS000G006082F01AtanPositive.hi = N3.frac (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F01AtanPositive_exact : atanP q11EdgeS000G006082F01AtanMagnitude = q11EdgeS000G006082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082F01AtanMagnitude q11EdgeS000G006082F01AtanReduced q11EdgeS000G006082F01AtanShifted q11EdgeS000G006082F01AtanPositive
    q11EdgeS000G006082F01AtanReduced_exact q11EdgeS000G006082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F01AtanMagnitude = N3.frac (19532167746400800367309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (19532167746400800367309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19475084011850800367308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082F01AtanShifted.lo = N3.frac (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b55e6222cb96d95
  have hBridge24 : q11EdgeS000G006082F01AtanShifted.hi = N3.frac (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5279cd551a90d008
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (55158835511962169926877933664867697753919669804907069766093121274119190529422813786898267747883602938212996158710161064167450238150176315188304065540315661 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F01AtanShifted.hi) = N3.frac (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (55158835494796744701171894838865373623007905795103045863704790115817474866154542567939270424267633629405247294524609590888449077697355399803174654094943731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F01AtanShifted.lo) = N3.frac (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082F01AtanPositive.lo = N3.frac (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4b8cd40e763c961
  have hBridge46 : q11EdgeS000G006082F01AtanPositive.hi = N3.frac (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db1288f9980f7cbe
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F01AtanShifted.hi) = q11EdgeS000G006082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F01AtanShifted.lo) = q11EdgeS000G006082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082F01AtanValue_exact : atanI q11EdgeS000G006082F01AtanArgument = q11EdgeS000G006082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082F01AtanArgument q11EdgeS000G006082F01AtanMagnitude q11EdgeS000G006082F01AtanPositive q11EdgeS000G006082F01AtanValue
    q11EdgeS000G006082F01AtanMagnitude_exact q11EdgeS000G006082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F01AtanArgument = N3.frac (19532167746400800367309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (19532167746400800367309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532167746400800367309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F01AtanPositive.lo = N3.frac (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4b8cd40e763c961
  have hBridge10 : q11EdgeS000G006082F01AtanPositive.hi = N3.frac (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db1288f9980f7cbe
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723895457748 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 207531687386859529055556967698271993540887650895676310787291805036798007833206140193254455186126273095870623807273454470534221508548787844384793300266065742201263275114496 rfl
  have hInt13 : (564411136186933019646425665092522474806132399216231516348462453019463172279872804671327921777877277507109324285860858913057822142606866947286692124692665345051969475882471 : Int) * 1099511627776 < ((1723895457748 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152453371042539178304658193174772937639773093645363370468262051593793659303142896244042667149860916256819050720377774529978940896503476633367119603209134257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G006082F01AtanPositive.lo) = N3.frac (1723895457748) 1099511627776 := root129_rdn_cert (1723895457748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723895457750 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207531689365898316899359280895827957092688877524222527992398774336261237652361968563459573483495438890434936457817062904907835588719896197810038545663807210190240871350271 rfl
  have hInt17 : (564411136187260424151584546508517474097993895324128464482728571286050773404947652491829798977305970346095274101645896473310020995142675981452945250016063796842889684931097 : Int) * 1099511627776 ≤ (1723895457750 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152453369063500390460855879977216974087971867016817153263155082294330429483987067873837548852491750462254738069834166095605326816332368279941874357811392789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G006082F01AtanPositive.hi) = N3.frac (1723895457750) 1099511627776 := root129_rup_cert (1723895457750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082F01AtanValue.lo = N3.frac (430973864437) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G006082F01AtanValue.hi = N3.frac (861947728875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723895457748 : Int) * 274877906944 = (430973864437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082F01AtanPositive.lo) = q11EdgeS000G006082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723895457750 : Int) * 549755813888 = (861947728875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082F01AtanPositive.hi) = q11EdgeS000G006082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082F01 : EV := ⟨⟨((1577088601817 : Rat) / 1099511627776), ((788544300911 : Rat) / 549755813888)⟩, ⟨((749099601843 : Rat) / 549755813888), ((1498199203687 : Rat) / 1099511627776)⟩, ⟨((430973864437 : Rat) / 274877906944), ((861947728875 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G006082F01AtU_exact : edge q11EdgeS000G006082F01U q11EdgeS000G006082Y = q11EdgeS000G006082F01 := by
  refine q11Edge082_exact q11EdgeS000G006082F01U q11EdgeS000G006082Y q11EdgeS000G006082F01LogArgument q11EdgeS000G006082F01AtanArgument q11EdgeS000G006082F01LogValue q11EdgeS000G006082F01AtanValue q11EdgeS000G006082F01
    q11EdgeS000G006082F01LogArgument_exact q11EdgeS000G006082F01AtanArgument_exact q11EdgeS000G006082F01LogValue_exact q11EdgeS000G006082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F01U = N3.frac (19532167746400800367309) (5000124275004297205000) := rfl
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
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (19532167746400800367309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532167746400800367309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082F01LogValue.lo = N3.frac (749099601843) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G006082F01LogValue.hi = N3.frac (1498199203687) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749099601843 : Int) * (549755813888 : Int) = (749099601843 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.lo) = N3.frac (749099601843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1498199203687 : Int) * (1099511627776 : Int) = (1498199203687 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.hi) = N3.frac (1498199203687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082F01AtanValue.lo = N3.frac (430973864437) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G006082F01AtanValue.hi = N3.frac (861947728875) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749099601843 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199343787955 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.lo) - (1 : Rat)) = N3.frac (199343787955) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42289959851478974532803362816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19532167746400800367309 : Int) * (199343787955 : Int) * (42289959851478974532803362816000 : Int) = (59901789316000174813278944768663 : Int) * 5000124275004297205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.lo) - (1 : Rat))) = N3.frac (59901789316000174813278944768663) (42289959851478974532803362816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (430973864437 : Int) * (2147537023707916675493920768 : Int) = (38439996367983426872421875 : Int) * 1000024855000859441 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.lo) = N3.frac (38439996367983426872421875) (2147537023707916675493920768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42289959851478974532803362816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549769478069226668926443716608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((59901789316000174813278944768663 : Int) * 2147537023707916675493920768 + (38439996367983426872421875 : Int) * 42289959851478974532803362816000) * (549769478069226668926443716608000 : Int) = (788563900178206029851966281992619 : Int) * 42289959851478974532803362816000 * 2147537023707916675493920768 := rfl
  have hBridge57 : ((q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.lo)) = N3.frac (788563900178206029851966281992619) (549769478069226668926443716608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1498199203687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398687575911 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.hi) - (1 : Rat)) = N3.frac (398687575911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19532167746400800367309 : Int) * (398687575911 : Int) * (5497694780692266689264437166080000 : Int) = (7787232611099554893472663620293499 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.hi) - (1 : Rat))) = N3.frac (7787232611099554893472663620293499) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (861947728875 : Int) * (4295074047415833350987841536 : Int) = (76879992736056047080078125 : Int) * 1000024855000859441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.hi) = N3.frac (76879992736056047080078125) (4295074047415833350987841536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (422899598514789745328033628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7787232611099554893472663620293499 : Int) * 4295074047415833350987841536 + (76879992736056047080078125 : Int) * 5497694780692266689264437166080000) * (422899598514789745328033628160000 : Int) = (606587615523208202595012586176423 : Int) * 5497694780692266689264437166080000 * 4295074047415833350987841536 := rfl
  have hBridge77 : ((q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.hi)) = N3.frac (606587615523208202595012586176423) (422899598514789745328033628160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549769478069226668926443716608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1577088601817 : Int) * 549769478069226668926443716608000 ≤ (788563900178206029851966281992619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471956330380413584515451630649344 rfl
  have hInt80 : (788563900178206029851966281992619 : Int) * 1099511627776 < ((1577088601817 : Int)+1) * 549769478069226668926443716608000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77813147688813084410992085958655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.lo))) = N3.frac (1577088601817) 1099511627776 := root129_rdn_cert (1577088601817 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (422899598514789745328033628160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1577088601822 : Int)-1) * 422899598514789745328033628160000 < (606587615523208202595012586176423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333089091820254295922115763765247 rfl
  have hInt84 : (606587615523208202595012586176423 : Int) * 1099511627776 ≤ (1577088601822 : Int) * 422899598514789745328033628160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89810506694535449405917864394752 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.hi))) = N3.frac (1577088601822) 1099511627776 := root129_rup_cert (1577088601822 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082F01.g.lo = N3.frac (1577088601817) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1577088601817 : Int) * 1099511627776 = (1577088601817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.lo))) = q11EdgeS000G006082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082F01.g.hi = N3.frac (788544300911) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1577088601822 : Int) * 549755813888 = (788544300911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F01AtanValue.hi))) = q11EdgeS000G006082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082F01.l.lo = N3.frac (749099601843) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749099601843 : Int) * 549755813888 = (749099601843 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.lo) = q11EdgeS000G006082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082F01.l.hi = N3.frac (1498199203687) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1498199203687 : Int) * 1099511627776 = (1498199203687 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F01LogValue.hi) = q11EdgeS000G006082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082F01.a.lo = N3.frac (430973864437) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430973864437 : Int) * 274877906944 = (430973864437 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G006082F01AtanValue.lo = q11EdgeS000G006082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082F01.a.hi = N3.frac (861947728875) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861947728875 : Int) * 549755813888 = (861947728875 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G006082F01AtanValue.hi = q11EdgeS000G006082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082F01_exact : edge (q11EdgeS000G006082X + frequencyEdge 1) q11EdgeS000G006082Y = q11EdgeS000G006082F01 := by
  rw [q11EdgeS000G006082F01U_exact]
  exact q11EdgeS000G006082F01AtU_exact

end Li2Lean.P0.Q11Data
end
