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
def q11EdgeS000G006082P04U : Rat := ((8281888127641131656059 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082P04LogArgument : Rat := ((68592929511513304293431309223386955871411481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082P04AtanArgument : Rat := ((8281888127641131656059 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082P04U_exact : q11EdgeS000G006082X - pinnedEdge 4 = q11EdgeS000G006082P04U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (24 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (8281888127641131656059 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 4) = N3.frac (8281888127641131656059) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P04U = N3.frac (8281888127641131656059) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281888127641131656059 : Int) * 5000124275004297205000 = (8281888127641131656059 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 4) = q11EdgeS000G006082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P04LogArgument_exact : q11EdgeS000G006082P04U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P04LogArgument := by
  have hBridge1 : q11EdgeS000G006082P04U = N3.frac (8281888127641131656059) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281888127641131656059 : Int) * (8281888127641131656059 : Int) * (25001242765487248743070321215970812025000000 : Int) = (68589670958763129429728809223386955871411481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082P04U * q11EdgeS000G006082P04U) = N3.frac (68589670958763129429728809223386955871411481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04U ^ 2) = (q11EdgeS000G006082P04U * q11EdgeS000G006082P04U) := pow_two q11EdgeS000G006082P04U
  have hBridge8 : (q11EdgeS000G006082P04U ^ 2) = N3.frac (68589670958763129429728809223386955871411481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68589670958763129429728809223386955871411481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (68592929511513304293431309223386955871411481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P04U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (68592929511513304293431309223386955871411481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P04LogArgument = N3.frac (68592929511513304293431309223386955871411481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68592929511513304293431309223386955871411481 : Int) * 25001242765487248743070321215970812025000000 = (68592929511513304293431309223386955871411481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082P04U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P04AtanArgument_exact : q11EdgeS000G006082P04U / q11EdgeS000G006082Y = q11EdgeS000G006082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P04U = N3.frac (8281888127641131656059) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281888127641131656059 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (8281888127641131656059 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P04U / q11EdgeS000G006082Y) = N3.frac (8281888127641131656059) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P04AtanArgument = N3.frac (8281888127641131656059) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281888127641131656059 : Int) * 57083734550000000000 = (8281888127641131656059 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P04U / q11EdgeS000G006082Y) = q11EdgeS000G006082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P04LogK : Int := 2
def q11EdgeS000G006082P04LogDown : Rat := ((5891794895 : Rat) / 8589934592)
def q11EdgeS000G006082P04LogUp : Rat := ((754149746561 : Rat) / 1099511627776)
def q11EdgeS000G006082P04LogY : Rat := ((-2698139697 : Rat) / 14481729487)
theorem q11EdgeS000G006082P04LogK_exact : logRed q11EdgeS000G006082P04LogArgument = q11EdgeS000G006082P04LogK := by
  have hBridge1 : q11EdgeS000G006082P04LogArgument = N3.frac (68592929511513304293431309223386955871411481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4184174166100237329715713092844182775053079 : Int) * 68592929511513304293431309223386955871411481 + (11479619886552271919464989672502811372064577 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P04LogArgument.num = (68592929511513304293431309223386955871411481 : Int) ∧ q11EdgeS000G006082P04LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-4184174166100237329715713092844182775053079) (11479619886552271919464989672502811372064577) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68592929511513304293431309223386955871411481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68592929511513304293431309223386955871411481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68592929511513304293431309223386955871411481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50002485530974497486140642431941624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68592929511513304293431309223386955871411481 : Int) * 1 * (50002485530974497486140642431941624050000000 : Int) = (68592929511513304293431309223386955871411481 : Int) * 25001242765487248743070321215970812025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P04LogArgument / pow2z (1 : Int)) = N3.frac (68592929511513304293431309223386955871411481) (50002485530974497486140642431941624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50002485530974497486140642431941624050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50002485530974497486140642431941624049999999 rfl
  have hInt41 : (4 : Int) * 50002485530974497486140642431941624050000000 < (68592929511513304293431309223386955871411481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5768846410641922935731357942394371414234442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G006082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68592929511513304293431309223386955871411481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G006082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G006082P04LogDown_exact : rdn (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK) = q11EdgeS000G006082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogArgument = N3.frac (68592929511513304293431309223386955871411481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68592929511513304293431309223386955871411481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (68592929511513304293431309223386955871411481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK) = N3.frac (68592929511513304293431309223386955871411481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100004971061948994972281284863883248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754149746560 : Int) * 100004971061948994972281284863883248100000000 ≤ (68592929511513304293431309223386955871411481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19453118758423143520278606056516481004896256 rfl
  have hInt18 : (68592929511513304293431309223386955871411481 : Int) * 1099511627776 < ((754149746560 : Int)+1) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80551852303525851452002678807366767095103743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK)) = N3.frac (754149746560) 1099511627776 := root129_rdn_cert (754149746560 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P04LogDown = N3.frac (5891794895) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754149746560 : Int) * 8589934592 = (5891794895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK)) = q11EdgeS000G006082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P04LogUp_exact : rup (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK) = q11EdgeS000G006082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogArgument = N3.frac (68592929511513304293431309223386955871411481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68592929511513304293431309223386955871411481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (68592929511513304293431309223386955871411481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK) = N3.frac (68592929511513304293431309223386955871411481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100004971061948994972281284863883248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754149746561 : Int)-1) * 100004971061948994972281284863883248100000000 < (68592929511513304293431309223386955871411481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19453118758423143520278606056516481004896255 rfl
  have hInt18 : (68592929511513304293431309223386955871411481 : Int) * 1099511627776 ≤ (754149746561 : Int) * 100004971061948994972281284863883248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80551852303525851452002678807366767095103744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK)) = N3.frac (754149746561) 1099511627776 := root129_rup_cert (754149746561 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P04LogUp = N3.frac (754149746561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754149746561 : Int) * 1099511627776 = (754149746561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P04LogArgument / pow2z q11EdgeS000G006082P04LogK)) = q11EdgeS000G006082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P04LogY_exact : logCoordinate q11EdgeS000G006082P04LogDown = q11EdgeS000G006082P04LogY := by
  have hBridge1 : q11EdgeS000G006082P04LogDown = N3.frac (5891794895) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5891794895 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-2698139697 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P04LogDown - (1 : Rat)) = N3.frac (-2698139697) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((5891794895 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (14481729487 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P04LogDown + (1 : Rat)) = N3.frac (14481729487) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2698139697 : Int) * 8589934592 * (14481729487 : Int) = (-2698139697 : Int) * 8589934592 * (14481729487 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P04LogDown - (1 : Rat)) / (q11EdgeS000G006082P04LogDown + (1 : Rat))) = N3.frac (-2698139697) (14481729487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P04LogDown = ((q11EdgeS000G006082P04LogDown - (1 : Rat)) / (q11EdgeS000G006082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P04LogDown = N3.frac (-2698139697) (14481729487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt23 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2698139697 : Int) * 14481729487 = (-2698139697 : Int) * 14481729487 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P04LogDown = q11EdgeS000G006082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P04LogH0 : Rat := ((14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268 : Rat) / 14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715)
def q11EdgeS000G006082P04LogH1 : Rat := ((69152778833149876795773237078068469149905023890389866182896636419091065899493659651 : Rat) / 203120026831336374374712260216569189218059745111902089457835574930076045053539465705)
def q11EdgeS000G006082P04LogH2 : Rat := ((66213901122351908533347606423607514796645595037337070045343008 : Rat) / 322842445935479078346249463496627617837223735085352286889053315)
def q11EdgeS000G006082P04LogH3 : Rat := ((45203886476167686916142317549574388524741 : Rat) / 307878784352906722618344768058421362777927)
def q11EdgeS000G006082P04LogH4 : Rat := ((215676818063803943740 : Rat) / 1887484400411807548521)
def q11EdgeS000G006082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P04LogP1 : Rat := ((7279957824527251809 : Rat) / 209720488934645283169)
def q11EdgeS000G006082P04LogP2 : Rat := ((52997785926895556840573401702093772481 : Rat) / 43982683478986674659763538294060194682561)
def q11EdgeS000G006082P04LogP3 : Rat := ((385821646341123579555319480465707126799444461972241668129 : Rat) / 9224069883870830809892841814189360509634963859581493911115809)
def q11EdgeS000G006082P04LogP4 : Rat := ((2808765313153048736919350131049037373084660034857490675484421118602192895361 : Rat) / 1934476446012727374997259621110182754457711858208591328169862618381676619557518721)
def q11EdgeS000G006082P04LogP5 : Rat := ((20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049 : Rat) / 405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849)
def q11EdgeS000G006082P04LogP6 : Rat := ((148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641 : Rat) / 85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481)
theorem q11EdgeS000G006082P04LogH6_exact : hsum (q11EdgeS000G006082P04LogY ^ 2) 6 0 = q11EdgeS000G006082P04LogH6 := by
  have hBridge1 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt2 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge6 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge8 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P04LogH5_exact : hsum (q11EdgeS000G006082P04LogY ^ 2) 5 1 = q11EdgeS000G006082P04LogH5 := by
  have hBridge1 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt2 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge6 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge8 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7279957824527251809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 209720488934645283169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH6)) = q11EdgeS000G006082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 5 0 q11EdgeS000G006082P04LogH6 q11EdgeS000G006082P04LogH5 q11EdgeS000G006082P04LogH6_exact hBridge32
theorem q11EdgeS000G006082P04LogH4_exact : hsum (q11EdgeS000G006082P04LogY ^ 2) 4 2 = q11EdgeS000G006082P04LogH4 := by
  have hBridge1 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt2 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge6 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge8 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogH4 = N3.frac (215676818063803943740) (1887484400411807548521) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7279957824527251809 : Int) * (1 : Int) * (209720488934645283169 : Int) = (661814347684295619 : Int) * 209720488934645283169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH5) = N3.frac (661814347684295619) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1887484400411807548521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209720488934645283169 + (661814347684295619 : Int) * 9) * (1887484400411807548521 : Int) = (215676818063803943740 : Int) * 9 * 209720488934645283169 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH5)) = N3.frac (215676818063803943740) (1887484400411807548521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1887484400411807548521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1887484400411807548521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215676818063803943740 : Int) * 1887484400411807548521 = (215676818063803943740 : Int) * 1887484400411807548521 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH5)) = q11EdgeS000G006082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 4 1 q11EdgeS000G006082P04LogH5 q11EdgeS000G006082P04LogH4 q11EdgeS000G006082P04LogH5_exact hBridge32
theorem q11EdgeS000G006082P04LogH3_exact : hsum (q11EdgeS000G006082P04LogY ^ 2) 3 3 = q11EdgeS000G006082P04LogH3 := by
  have hBridge1 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt2 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge6 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge8 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogH3 = N3.frac (45203886476167686916142317549574388524741) (307878784352906722618344768058421362777927) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P04LogH4 = N3.frac (215676818063803943740) (1887484400411807548521) := rfl
  have hInt19 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1887484400411807548521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43982683478986674659763538294060194682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7279957824527251809 : Int) * (215676818063803943740 : Int) * (43982683478986674659763538294060194682561 : Int) = (174457571025858893768397036502027691740 : Int) * 209720488934645283169 * 1887484400411807548521 := rfl
  have hBridge23 : ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH4) = N3.frac (174457571025858893768397036502027691740) (43982683478986674659763538294060194682561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43982683478986674659763538294060194682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307878784352906722618344768058421362777927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43982683478986674659763538294060194682561 + (174457571025858893768397036502027691740 : Int) * 7) * (307878784352906722618344768058421362777927 : Int) = (45203886476167686916142317549574388524741 : Int) * 7 * 43982683478986674659763538294060194682561 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH4)) = N3.frac (45203886476167686916142317549574388524741) (307878784352906722618344768058421362777927) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307878784352906722618344768058421362777927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307878784352906722618344768058421362777927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45203886476167686916142317549574388524741 : Int) * 307878784352906722618344768058421362777927 = (45203886476167686916142317549574388524741 : Int) * 307878784352906722618344768058421362777927 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH4)) = q11EdgeS000G006082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 3 2 q11EdgeS000G006082P04LogH4 q11EdgeS000G006082P04LogH3 q11EdgeS000G006082P04LogH4_exact hBridge32
theorem q11EdgeS000G006082P04LogH2_exact : hsum (q11EdgeS000G006082P04LogY ^ 2) 2 4 = q11EdgeS000G006082P04LogH2 := by
  have hBridge1 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt2 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge6 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge8 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogH2 = N3.frac (66213901122351908533347606423607514796645595037337070045343008) (322842445935479078346249463496627617837223735085352286889053315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P04LogH3 = N3.frac (45203886476167686916142317549574388524741) (307878784352906722618344768058421362777927) := rfl
  have hInt19 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307878784352906722618344768058421362777927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64568489187095815669249892699325523567444747017070457377810663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7279957824527251809 : Int) * (45203886476167686916142317549574388524741 : Int) * (64568489187095815669249892699325523567444747017070457377810663 : Int) = (329082387051218572819542744856398245840169604053322533506469 : Int) * 209720488934645283169 * 307878784352906722618344768058421362777927 := rfl
  have hBridge23 : ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH3) = N3.frac (329082387051218572819542744856398245840169604053322533506469) (64568489187095815669249892699325523567444747017070457377810663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64568489187095815669249892699325523567444747017070457377810663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (322842445935479078346249463496627617837223735085352286889053315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64568489187095815669249892699325523567444747017070457377810663 + (329082387051218572819542744856398245840169604053322533506469 : Int) * 5) * (322842445935479078346249463496627617837223735085352286889053315 : Int) = (66213901122351908533347606423607514796645595037337070045343008 : Int) * 5 * 64568489187095815669249892699325523567444747017070457377810663 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH3)) = N3.frac (66213901122351908533347606423607514796645595037337070045343008) (322842445935479078346249463496627617837223735085352286889053315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (322842445935479078346249463496627617837223735085352286889053315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (322842445935479078346249463496627617837223735085352286889053315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66213901122351908533347606423607514796645595037337070045343008 : Int) * 322842445935479078346249463496627617837223735085352286889053315 = (66213901122351908533347606423607514796645595037337070045343008 : Int) * 322842445935479078346249463496627617837223735085352286889053315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH3)) = q11EdgeS000G006082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 2 3 q11EdgeS000G006082P04LogH3 q11EdgeS000G006082P04LogH2 q11EdgeS000G006082P04LogH3_exact hBridge32
theorem q11EdgeS000G006082P04LogH1_exact : hsum (q11EdgeS000G006082P04LogY ^ 2) 1 5 = q11EdgeS000G006082P04LogH1 := by
  have hBridge1 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt2 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge6 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge8 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogH1 = N3.frac (69152778833149876795773237078068469149905023890389866182896636419091065899493659651) (203120026831336374374712260216569189218059745111902089457835574930076045053539465705) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P04LogH2 = N3.frac (66213901122351908533347606423607514796645595037337070045343008) (322842445935479078346249463496627617837223735085352286889053315) := rfl
  have hInt19 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (322842445935479078346249463496627617837223735085352286889053315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67706675610445458124904086738856396406019915037300696485945191643358681684513155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7279957824527251809 : Int) * (66213901122351908533347606423607514796645595037337070045343008 : Int) * (67706675610445458124904086738856396406019915037300696485945191643358681684513155235 : Int) = (482034407568139556956383446404024247961702951029723232317148258577461404993501472 : Int) * 209720488934645283169 * 322842445935479078346249463496627617837223735085352286889053315 := rfl
  have hBridge23 : ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH2) = N3.frac (482034407568139556956383446404024247961702951029723232317148258577461404993501472) (67706675610445458124904086738856396406019915037300696485945191643358681684513155235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67706675610445458124904086738856396406019915037300696485945191643358681684513155235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203120026831336374374712260216569189218059745111902089457835574930076045053539465705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67706675610445458124904086738856396406019915037300696485945191643358681684513155235 + (482034407568139556956383446404024247961702951029723232317148258577461404993501472 : Int) * 3) * (203120026831336374374712260216569189218059745111902089457835574930076045053539465705 : Int) = (69152778833149876795773237078068469149905023890389866182896636419091065899493659651 : Int) * 3 * 67706675610445458124904086738856396406019915037300696485945191643358681684513155235 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH2)) = N3.frac (69152778833149876795773237078068469149905023890389866182896636419091065899493659651) (203120026831336374374712260216569189218059745111902089457835574930076045053539465705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203120026831336374374712260216569189218059745111902089457835574930076045053539465705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203120026831336374374712260216569189218059745111902089457835574930076045053539465705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69152778833149876795773237078068469149905023890389866182896636419091065899493659651 : Int) * 203120026831336374374712260216569189218059745111902089457835574930076045053539465705 = (69152778833149876795773237078068469149905023890389866182896636419091065899493659651 : Int) * 203120026831336374374712260216569189218059745111902089457835574930076045053539465705 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH2)) = q11EdgeS000G006082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 1 4 q11EdgeS000G006082P04LogH2 q11EdgeS000G006082P04LogH1 q11EdgeS000G006082P04LogH2_exact hBridge32
theorem q11EdgeS000G006082P04LogH0_exact : hsum (q11EdgeS000G006082P04LogY ^ 2) 0 6 = q11EdgeS000G006082P04LogH0 := by
  have hBridge1 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt2 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge6 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge8 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P04LogH0 = N3.frac (14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268) (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P04LogH1 = N3.frac (69152778833149876795773237078068469149905023890389866182896636419091065899493659651) (203120026831336374374712260216569189218059745111902089457835574930076045053539465705) := rfl
  have hInt19 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203120026831336374374712260216569189218059745111902089457835574930076045053539465705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7279957824527251809 : Int) * (69152778833149876795773237078068469149905023890389866182896636419091065899493659651 : Int) * (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) = (167809771118063987960393536368330004532917060704299580250962552647548508191833170615312267886340019553 : Int) * 209720488934645283169 * 203120026831336374374712260216569189218059745111902089457835574930076045053539465705 := rfl
  have hBridge23 : ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH1) = N3.frac (167809771118063987960393536368330004532917060704299580250962552647548508191833170615312267886340019553) (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 + (167809771118063987960393536368330004532917060704299580250962552647548508191833170615312267886340019553 : Int) * 1) * (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) = (14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268 : Int) * 1 * 14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH1)) = N3.frac (14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268) (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268 : Int) * 14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 = (14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268 : Int) * 14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P04LogY ^ 2) * q11EdgeS000G006082P04LogH1)) = q11EdgeS000G006082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 0 5 q11EdgeS000G006082P04LogH1 q11EdgeS000G006082P04LogH0 q11EdgeS000G006082P04LogH1_exact hBridge32
theorem q11EdgeS000G006082P04LogP0_exact : (q11EdgeS000G006082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P04LogP0 := by
  have hBridge1 : q11EdgeS000G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P04LogP1_exact : (q11EdgeS000G006082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P04LogP1 := by
  have hBridge1 : q11EdgeS000G006082P04LogP1 = N3.frac (7279957824527251809) (209720488934645283169) := rfl
  have hBridge2 : q11EdgeS000G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt4 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge8 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge10 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7279957824527251809 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 1 * 209720488934645283169 := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogP0 * (q11EdgeS000G006082P04LogY ^ 2)) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7279957824527251809 : Int) * 209720488934645283169 = (7279957824527251809 : Int) * 209720488934645283169 := rfl
  have hBridge19 : (q11EdgeS000G006082P04LogP0 * (q11EdgeS000G006082P04LogY ^ 2)) = q11EdgeS000G006082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 0 q11EdgeS000G006082P04LogP0 q11EdgeS000G006082P04LogP1 q11EdgeS000G006082P04LogP0_exact hBridge19
theorem q11EdgeS000G006082P04LogP2_exact : (q11EdgeS000G006082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P04LogP2 := by
  have hBridge1 : q11EdgeS000G006082P04LogP2 = N3.frac (52997785926895556840573401702093772481) (43982683478986674659763538294060194682561) := rfl
  have hBridge2 : q11EdgeS000G006082P04LogP1 = N3.frac (7279957824527251809) (209720488934645283169) := rfl
  have hBridge3 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt4 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge8 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge10 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge9.trans hBridge8
  have hInt11 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43982683478986674659763538294060194682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7279957824527251809 : Int) * (7279957824527251809 : Int) * (43982683478986674659763538294060194682561 : Int) = (52997785926895556840573401702093772481 : Int) * 209720488934645283169 * 209720488934645283169 := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogP1 * (q11EdgeS000G006082P04LogY ^ 2)) = N3.frac (52997785926895556840573401702093772481) (43982683478986674659763538294060194682561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43982683478986674659763538294060194682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43982683478986674659763538294060194682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52997785926895556840573401702093772481 : Int) * 43982683478986674659763538294060194682561 = (52997785926895556840573401702093772481 : Int) * 43982683478986674659763538294060194682561 := rfl
  have hBridge19 : (q11EdgeS000G006082P04LogP1 * (q11EdgeS000G006082P04LogY ^ 2)) = q11EdgeS000G006082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 1 q11EdgeS000G006082P04LogP1 q11EdgeS000G006082P04LogP2 q11EdgeS000G006082P04LogP1_exact hBridge19
theorem q11EdgeS000G006082P04LogP3_exact : (q11EdgeS000G006082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P04LogP3 := by
  have hBridge1 : q11EdgeS000G006082P04LogP3 = N3.frac (385821646341123579555319480465707126799444461972241668129) (9224069883870830809892841814189360509634963859581493911115809) := rfl
  have hBridge2 : q11EdgeS000G006082P04LogP2 = N3.frac (52997785926895556840573401702093772481) (43982683478986674659763538294060194682561) := rfl
  have hBridge3 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt4 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge8 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge10 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge9.trans hBridge8
  have hInt11 : (43982683478986674659763538294060194682561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9224069883870830809892841814189360509634963859581493911115809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52997785926895556840573401702093772481 : Int) * (7279957824527251809 : Int) * (9224069883870830809892841814189360509634963859581493911115809 : Int) = (385821646341123579555319480465707126799444461972241668129 : Int) * 43982683478986674659763538294060194682561 * 209720488934645283169 := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogP2 * (q11EdgeS000G006082P04LogY ^ 2)) = N3.frac (385821646341123579555319480465707126799444461972241668129) (9224069883870830809892841814189360509634963859581493911115809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9224069883870830809892841814189360509634963859581493911115809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9224069883870830809892841814189360509634963859581493911115809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385821646341123579555319480465707126799444461972241668129 : Int) * 9224069883870830809892841814189360509634963859581493911115809 = (385821646341123579555319480465707126799444461972241668129 : Int) * 9224069883870830809892841814189360509634963859581493911115809 := rfl
  have hBridge19 : (q11EdgeS000G006082P04LogP2 * (q11EdgeS000G006082P04LogY ^ 2)) = q11EdgeS000G006082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 2 q11EdgeS000G006082P04LogP2 q11EdgeS000G006082P04LogP3 q11EdgeS000G006082P04LogP2_exact hBridge19
theorem q11EdgeS000G006082P04LogP4_exact : (q11EdgeS000G006082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P04LogP4 := by
  have hBridge1 : q11EdgeS000G006082P04LogP4 = N3.frac (2808765313153048736919350131049037373084660034857490675484421118602192895361) (1934476446012727374997259621110182754457711858208591328169862618381676619557518721) := rfl
  have hBridge2 : q11EdgeS000G006082P04LogP3 = N3.frac (385821646341123579555319480465707126799444461972241668129) (9224069883870830809892841814189360509634963859581493911115809) := rfl
  have hBridge3 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt4 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge8 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge10 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge9.trans hBridge8
  have hInt11 : (9224069883870830809892841814189360509634963859581493911115809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1934476446012727374997259621110182754457711858208591328169862618381676619557518721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385821646341123579555319480465707126799444461972241668129 : Int) * (7279957824527251809 : Int) * (1934476446012727374997259621110182754457711858208591328169862618381676619557518721 : Int) = (2808765313153048736919350131049037373084660034857490675484421118602192895361 : Int) * 9224069883870830809892841814189360509634963859581493911115809 * 209720488934645283169 := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogP3 * (q11EdgeS000G006082P04LogY ^ 2)) = N3.frac (2808765313153048736919350131049037373084660034857490675484421118602192895361) (1934476446012727374997259621110182754457711858208591328169862618381676619557518721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1934476446012727374997259621110182754457711858208591328169862618381676619557518721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1934476446012727374997259621110182754457711858208591328169862618381676619557518721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2808765313153048736919350131049037373084660034857490675484421118602192895361 : Int) * 1934476446012727374997259621110182754457711858208591328169862618381676619557518721 = (2808765313153048736919350131049037373084660034857490675484421118602192895361 : Int) * 1934476446012727374997259621110182754457711858208591328169862618381676619557518721 := rfl
  have hBridge19 : (q11EdgeS000G006082P04LogP3 * (q11EdgeS000G006082P04LogY ^ 2)) = q11EdgeS000G006082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 3 q11EdgeS000G006082P04LogP3 q11EdgeS000G006082P04LogP4 q11EdgeS000G006082P04LogP3_exact hBridge19
theorem q11EdgeS000G006082P04LogP5_exact : (q11EdgeS000G006082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P04LogP5 := by
  have hBridge1 : q11EdgeS000G006082P04LogP5 = N3.frac (20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049) (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849) := rfl
  have hBridge2 : q11EdgeS000G006082P04LogP4 = N3.frac (2808765313153048736919350131049037373084660034857490675484421118602192895361) (1934476446012727374997259621110182754457711858208591328169862618381676619557518721) := rfl
  have hBridge3 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt4 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge8 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge10 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge9.trans hBridge8
  have hInt11 : (1934476446012727374997259621110182754457711858208591328169862618381676619557518721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2808765313153048736919350131049037373084660034857490675484421118602192895361 : Int) * (7279957824527251809 : Int) * (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 : Int) = (20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049 : Int) * 1934476446012727374997259621110182754457711858208591328169862618381676619557518721 * 209720488934645283169 := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogP4 * (q11EdgeS000G006082P04LogY ^ 2)) = N3.frac (20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049) (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049 : Int) * 405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 = (20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049 : Int) * 405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 := rfl
  have hBridge19 : (q11EdgeS000G006082P04LogP4 * (q11EdgeS000G006082P04LogY ^ 2)) = q11EdgeS000G006082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 4 q11EdgeS000G006082P04LogP4 q11EdgeS000G006082P04LogP5 q11EdgeS000G006082P04LogP4_exact hBridge19
theorem q11EdgeS000G006082P04LogP6_exact : (q11EdgeS000G006082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P04LogP6 := by
  have hBridge1 : q11EdgeS000G006082P04LogP6 = N3.frac (148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641) (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481) := rfl
  have hBridge2 : q11EdgeS000G006082P04LogP5 = N3.frac (20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049) (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849) := rfl
  have hBridge3 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hInt4 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge8 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge10 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge9.trans hBridge8
  have hInt11 : (405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20447693018749273854205737083931757395556069857808396881528471528328659098241335009910034958049 : Int) * (7279957824527251809 : Int) * (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 : Int) = (148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641 : Int) * 405699346090344124962710604784234398205591916956361075887529754205882044400963098844579616472063706849 * 209720488934645283169 := rfl
  have hBridge15 : (q11EdgeS000G006082P04LogP5 * (q11EdgeS000G006082P04LogY ^ 2)) = N3.frac (148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641) (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641 : Int) * 85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 = (148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641 : Int) * 85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 := rfl
  have hBridge19 : (q11EdgeS000G006082P04LogP5 * (q11EdgeS000G006082P04LogY ^ 2)) = q11EdgeS000G006082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04LogY ^ 2) 5 q11EdgeS000G006082P04LogP5 q11EdgeS000G006082P04LogP6 q11EdgeS000G006082P04LogP5_exact hBridge19
def q11EdgeS000G006082P04LogPositive : QI := ⟨((554848711175 : Rat) / 549755813888), ((1109697423837 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P04LogPositive_exact : logPos q11EdgeS000G006082P04LogArgument q11EdgeS000G006082P04LogK = q11EdgeS000G006082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P04LogArgument q11EdgeS000G006082P04LogK q11EdgeS000G006082P04LogDown q11EdgeS000G006082P04LogUp q11EdgeS000G006082P04LogY q11EdgeS000G006082P04LogH0 q11EdgeS000G006082P04LogP6 q11EdgeS000G006082P04LogPositive
    q11EdgeS000G006082P04LogDown_exact q11EdgeS000G006082P04LogUp_exact q11EdgeS000G006082P04LogY_exact q11EdgeS000G006082P04LogH0_exact q11EdgeS000G006082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P04LogDown = N3.frac (5891794895) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G006082P04LogUp = N3.frac (754149746561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082P04LogY = N3.frac (-2698139697) (14481729487) := rfl
  have hBridge7 : q11EdgeS000G006082P04LogH0 = N3.frac (14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268) (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715) := rfl
  have hBridge8 : q11EdgeS000G006082P04LogP6 = N3.frac (148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641) (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (5891794895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5891794894 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (14481729487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14481729486 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2698139697 : Int) * 1 < (0 : Int) * 14481729487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2698139696 rfl
  have hBridge16 : q11EdgeS000G006082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082P04LogY) = N3.frac (2698139697) (14481729487) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2698139697) (14481729487))
  have hInt18 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2698139697 : Int) * (14367286884280108361655264703816533941728634154176937236314503949853420062225541630175598844408569759268 : Int) * (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 : Int) = (-38764947080663605638043702326410337633125912612974812719177633083962810001106944039702876322846088554474724461796 : Int) * 14481729487 * 14199477113162044373694871167448203937195717093472637656063541397205871554033708459560286576522229739715 := rfl
  have hBridge22 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0) = N3.frac (-38764947080663605638043702326410337633125912612974812719177633083962810001106944039702876322846088554474724461796) (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38764947080663605638043702326410337633125912612974812719177633083962810001106944039702876322846088554474724461796 : Int) * (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 : Int) = (-77529894161327211276087404652820675266251825225949625438355266167925620002213888079405752645692177108949448923592 : Int) * 1 * 205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) = N3.frac (-77529894161327211276087404652820675266251825225949625438355266167925620002213888079405752645692177108949448923592) (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1232155727169292877470371667248663872306151240178493413347926226182455884805329067354513048564686324721316164331511739193615043471247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2698139697 : Int) * (148858342785375038023255916546922319069529677511398872764040247412593304743987071701691729131512428184260574360641 : Int) * (1232155727169292877470371667248663872306151240178493413347926226182455884805329067354513048564686324721316164331511739193615043471247 : Int) = (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777 : Int) * 14481729487 * 85083465222532842183200467570552947472423066410679282242273403555287379937877240874228259817285891325758622377691409724481 := rfl
  have hBridge32 : ((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) = N3.frac (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777) (1232155727169292877470371667248663872306151240178493413347926226182455884805329067354513048564686324721316164331511739193615043471247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (14481729487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2698139697 : Int) * (-2698139697 : Int) * (209720488934645283169 : Int) = (7279957824527251809 : Int) * 14481729487 * 14481729487 := rfl
  have hBridge37 : (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) = N3.frac (7279957824527251809) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082P04LogY ^ 2) = (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogY) := pow_two q11EdgeS000G006082P04LogY
  have hBridge39 : (q11EdgeS000G006082P04LogY ^ 2) = N3.frac (7279957824527251809) (209720488934645283169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 209720488934645283169 - (7279957824527251809 : Int) * 1) * (209720488934645283169 : Int) = (202440531110118031360 : Int) * 1 * 209720488934645283169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2)) = N3.frac (202440531110118031360) (209720488934645283169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1232155727169292877470371667248663872306151240178493413347926226182455884805329067354513048564686324721316164331511739193615043471247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (209720488934645283169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1189384313786609638532784922513351916682798198931368695716284118418198072409394319547758446196410445983424903831292750175061860679680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (202440531110118031360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777 : Int) * 209720488934645283169 * (1189384313786609638532784922513351916682798198931368695716284118418198072409394319547758446196410445983424903831292750175061860679680 : Int) = (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777 : Int) * 1232155727169292877470371667248663872306151240178493413347926226182455884805329067354513048564686324721316164331511739193615043471247 * (202440531110118031360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))) = N3.frac (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777) (1189384313786609638532784922513351916682798198931368695716284118418198072409394319547758446196410445983424903831292750175061860679680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1189384313786609638532784922513351916682798198931368695716284118418198072409394319547758446196410445983424903831292750175061860679680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777 : Int) * (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) = (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777 : Int) * 1 * 1189384313786609638532784922513351916682798198931368695716284118418198072409394319547758446196410445983424903831292750175061860679680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2)))) = N3.frac (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777) (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G006082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G006082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G006082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754149746561 : Int) * 8589934592 - (5891794895 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge71 : (q11EdgeS000G006082P04LogUp - q11EdgeS000G006082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754149746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5891794895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 8589934592 * (754149746560 : Int) = (1 : Int) * 1099511627776 * (5891794895 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082P04LogUp - q11EdgeS000G006082P04LogDown) / q11EdgeS000G006082P04LogDown) = N3.frac (1) (754149746560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-77529894161327211276087404652820675266251825225949625438355266167925620002213888079405752645692177108949448923592 : Int) * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 - (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777 : Int) * 205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205) * (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) = (-224217042557788027214208691849865863230211742398025725911400722741169914627522120787894267741749968376083664990519549996963335034993 : Int) * 205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) = N3.frac (-224217042557788027214208691849865863230211742398025725911400722741169914627522120787894267741749968376083664990519549996963335034993) (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-224217042557788027214208691849865863230211742398025725911400722741169914627522120787894267741749968376083664990519549996963335034993 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840) * (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 : Int) = (57239660372316907224138247270242434454108809661969274597798848828253991420521387631752457381935637764367468621524051491787146357017895679263988831 : Int) * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) + ((q11EdgeS000G006082P04LogK : Rat) * L2.lo)) = N3.frac (57239660372316907224138247270242434454108809661969274597798848828253991420521387631752457381935637764367468621524051491787146357017895679263988831) (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-77529894161327211276087404652820675266251825225949625438355266167925620002213888079405752645692177108949448923592 : Int) * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 + (401640603898853941123431197625370272256798126013113468605709105649619533246169940213119796426305016132815086274465876465777 : Int) * 205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205) * (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) = (-224217041754506819416500809603003467979471197884429473885173785529751703328283054295554387315510375523473632724889377448031582103439 : Int) * 205632986409660413815739462926300769502476712322652631971481951797561449493584469590775549169392256332619050476205 * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) = N3.frac (-224217041754506819416500809603003467979471197884429473885173785529751703328283054295554387315510375523473632724889377448031582103439) (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754149746560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (118938431378660963853278492251335191668279819893136869571628411841819807240939431954775844619641044598342490383129275017506186067968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-224217041754506819416500809603003467979471197884429473885173785529751703328283054295554387315510375523473632724889377448031582103439 : Int) * 754149746560 + (1 : Int) * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840) * (118938431378660963853278492251335191668279819893136869571628411841819807240939431954775844619641044598342490383129275017506186067968 : Int) = (-44843408350743651927655821932064188673871906315587185550172722596256440846437901066588502274047452339166337311916402682495267545475 : Int) * 594692156893304819266392461256675958341399099465684347858142059209099036204697159773879223098205222991712451915646375087530930339840 * 754149746560 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) + ((q11EdgeS000G006082P04LogUp - q11EdgeS000G006082P04LogDown) / q11EdgeS000G006082P04LogDown)) = N3.frac (-44843408350743651927655821932064188673871906315587185550172722596256440846437901066588502274047452339166337311916402682495267545475) (118938431378660963853278492251335191668279819893136869571628411841819807240939431954775844619641044598342490383129275017506186067968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (118938431378660963853278492251335191668279819893136869571628411841819807240939431954775844619641044598342490383129275017506186067968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44843408350743651927655821932064188673871906315587185550172722596256440846437901066588502274047452339166337311916402682495267545475 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 118938431378660963853278492251335191668279819893136869571628411841819807240939431954775844619641044598342490383129275017506186067968) * (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 : Int) = (57239660448998975817842372341132053279962633871430787170775906090562024323339008822144947239029649166478496994968985099887124061204267744824812449 : Int) * 118938431378660963853278492251335191668279819893136869571628411841819807240939431954775844619641044598342490383129275017506186067968 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) + ((q11EdgeS000G006082P04LogUp - q11EdgeS000G006082P04LogDown) / q11EdgeS000G006082P04LogDown)) + ((q11EdgeS000G006082P04LogK : Rat) * L2.hi)) = N3.frac (57239660448998975817842372341132053279962633871430787170775906090562024323339008822144947239029649166478496994968985099887124061204267744824812449) (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109697422350 : Int) * 56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 ≤ (57239660372316907224138247270242434454108809661969274597798848828253991420521387631752457381935637764367468621524051491787146357017895679263988831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9831671156548676845642344734924081338282851902753561669587265048519353577043032550837115067703252238278290706640894373632519469705569191493369856 rfl
  have hInt115 : (57239660372316907224138247270242434454108809661969274597798848828253991420521387631752457381935637764367468621524051491787146357017895679263988831 : Int) * 1099511627776 < ((1109697422350 : Int)+1) * 56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46882592463189407877486208775424806900757436971461025337758130917924570011203995778428405323589817886511181102331118631388664530294430808506630143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) + ((q11EdgeS000G006082P04LogK : Rat) * L2.lo))) = N3.frac (1109697422350) 1099511627776 := root129_rdn_cert (1109697422350 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109697423837 : Int)-1) * 56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 < (57239660448998975817842372341132053279962633871430787170775906090562024323339008822144947239029649166478496994968985099887124061204267744824812449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45261992920264520296348015991188287703997654356971489536996326610417993346556270361279911402801936368883746716484912991418454950462135753898983423 rfl
  have hInt119 : (57239660448998975817842372341132053279962633871430787170775906090562024323339008822144947239029649166478496994968985099887124061204267744824812449 : Int) * 1099511627776 ≤ (1109697423837 : Int) * 56714263619738084723128553510348888239040288874214587007345395966443923588247028329265520391293070124789471808972013005021184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11452270699473564426780537519160600535042634517243097470349069356025930241690757967985608988491133755905725092487100013602729049537864246101016576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) + ((q11EdgeS000G006082P04LogUp - q11EdgeS000G006082P04LogDown) / q11EdgeS000G006082P04LogDown)) + ((q11EdgeS000G006082P04LogK : Rat) * L2.hi))) = N3.frac (1109697423837) 1099511627776 := root129_rup_cert (1109697423837 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082P04LogPositive.lo = N3.frac (554848711175) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G006082P04LogPositive.hi = N3.frac (1109697423837) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109697422350 : Int) * 549755813888 = (554848711175 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) + ((q11EdgeS000G006082P04LogK : Rat) * L2.lo))) = q11EdgeS000G006082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109697423837 : Int) * 1099511627776 = (1109697423837 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082P04LogY * q11EdgeS000G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P04LogY) * q11EdgeS000G006082P04LogP6) / ((1 : Rat) - (q11EdgeS000G006082P04LogY ^ 2))))) + ((q11EdgeS000G006082P04LogUp - q11EdgeS000G006082P04LogDown) / q11EdgeS000G006082P04LogDown)) + ((q11EdgeS000G006082P04LogK : Rat) * L2.hi))) = q11EdgeS000G006082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082P04LogValue : QI := ⟨((554848711175 : Rat) / 549755813888), ((1109697423837 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P04LogValue_exact : logI q11EdgeS000G006082P04LogArgument = q11EdgeS000G006082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P04LogArgument q11EdgeS000G006082P04LogK q11EdgeS000G006082P04LogPositive q11EdgeS000G006082P04LogValue q11EdgeS000G006082P04LogK_exact q11EdgeS000G006082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P04LogArgument = N3.frac (68592929511513304293431309223386955871411481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (68592929511513304293431309223386955871411481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68592929511513304293431309223386955871411480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P04LogPositive.lo = N3.frac (554848711175) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082P04LogPositive.hi = N3.frac (1109697423837) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082P04LogValue.lo = N3.frac (554848711175) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082P04LogValue.hi = N3.frac (1109697423837) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554848711175 : Int) * 549755813888 = (554848711175 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082P04LogPositive.lo = q11EdgeS000G006082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109697423837 : Int) * 1099511627776 = (1109697423837 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082P04LogPositive.hi = q11EdgeS000G006082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P04AtanMagnitude : Rat := ((8281888127641131656059 : Rat) / 57083734550000000000)
def q11EdgeS000G006082P04AtanReduced : Rat := ((57083734550000000000 : Rat) / 8281888127641131656059)
def q11EdgeS000G006082P04AtanRatio : Rat := ((57083734550000000000 : Rat) / 8281888127641131656059)
def q11EdgeS000G006082P04AtanDown : Rat := ((3789246421 : Rat) / 549755813888)
def q11EdgeS000G006082P04AtanUp : Rat := ((7578492843 : Rat) / 1099511627776)
def q11EdgeS000G006082P04AtanIndex : Nat := 0
theorem q11EdgeS000G006082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P04AtanArgument = q11EdgeS000G006082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P04AtanArgument = N3.frac (8281888127641131656059) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (8281888127641131656059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281888127641131656059 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P04AtanMagnitude = N3.frac (8281888127641131656059) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281888127641131656059 : Int) * 57083734550000000000 = (8281888127641131656059 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082P04AtanArgument = q11EdgeS000G006082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P04AtanMagnitude = q11EdgeS000G006082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P04AtanMagnitude = N3.frac (8281888127641131656059) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (8281888127641131656059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8224804393091131656058 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (8281888127641131656059 : Int) = (57083734550000000000 : Int) * 1 * (8281888127641131656059 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P04AtanMagnitude) = N3.frac (57083734550000000000) (8281888127641131656059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P04AtanReduced = N3.frac (57083734550000000000) (8281888127641131656059) := rfl
  have hInt14 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 8281888127641131656059 = (57083734550000000000 : Int) * 8281888127641131656059 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P04AtanMagnitude) = q11EdgeS000G006082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P04AtanIndex_exact : atIdx q11EdgeS000G006082P04AtanReduced = q11EdgeS000G006082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P04AtanReduced = N3.frac (57083734550000000000) (8281888127641131656059) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281888127641131656059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281888127641131656058 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 8281888127641131656059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7825218251241131656058 rfl
  have hBridge13 : q11EdgeS000G006082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P04AtanIndex]
theorem q11EdgeS000G006082P04AtanRatio_exact : (q11EdgeS000G006082P04AtanReduced - (q11EdgeS000G006082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P04AtanReduced * ((q11EdgeS000G006082P04AtanIndex : Rat) / 4)) = q11EdgeS000G006082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P04AtanReduced = N3.frac (57083734550000000000) (8281888127641131656059) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 8281888127641131656059) * (8281888127641131656059 : Int) = (57083734550000000000 : Int) * 8281888127641131656059 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P04AtanReduced - ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (8281888127641131656059) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281888127641131656059 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P04AtanReduced * ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P04AtanReduced * ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (8281888127641131656059 : Int) = (57083734550000000000 : Int) * 8281888127641131656059 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P04AtanReduced - ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P04AtanReduced * ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (8281888127641131656059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P04AtanRatio = N3.frac (57083734550000000000) (8281888127641131656059) := rfl
  have hInt35 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281888127641131656059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 8281888127641131656059 = (57083734550000000000 : Int) * 8281888127641131656059 := rfl
  have hBridge38 : ((q11EdgeS000G006082P04AtanReduced - ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P04AtanReduced * ((q11EdgeS000G006082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P04AtanDown_exact : rdn q11EdgeS000G006082P04AtanRatio = q11EdgeS000G006082P04AtanDown := by
  have hBridge1 : q11EdgeS000G006082P04AtanRatio = N3.frac (57083734550000000000) (8281888127641131656059) := rfl
  have hInt2 : 0 < (8281888127641131656059 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7578492842 : Int) * 8281888127641131656059 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1030492260577262570322 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((7578492842 : Int)+1) * 8281888127641131656059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7251395867063869085736 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P04AtanRatio) = N3.frac (7578492842) 1099511627776 := root129_rdn_cert (7578492842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7578492842 : Int) * 549755813888 = (3789246421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P04AtanRatio) = q11EdgeS000G006082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P04AtanUp_exact : rup q11EdgeS000G006082P04AtanRatio = q11EdgeS000G006082P04AtanUp := by
  have hBridge1 : q11EdgeS000G006082P04AtanRatio = N3.frac (57083734550000000000) (8281888127641131656059) := rfl
  have hInt2 : 0 < (8281888127641131656059 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7578492843 : Int)-1) * 8281888127641131656059 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030492260577262570321 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (7578492843 : Int) * 8281888127641131656059 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7251395867063869085737 rfl
  have hBridge5 : (rup q11EdgeS000G006082P04AtanRatio) = N3.frac (7578492843) 1099511627776 := root129_rup_cert (7578492843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P04AtanUp = N3.frac (7578492843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7578492843 : Int) * 1099511627776 = (7578492843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P04AtanRatio) = q11EdgeS000G006082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P04AtanH0 : Rat := ((8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G006082P04AtanH1 : Rat := ((9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G006082P04AtanH2 : Rat := ((19130991679787397218341473482010480692134259802467982997153462123939763917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G006082P04AtanH3 : Rat := ((9042707248112894155975316281367545038242163343759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G006082P04AtanH4 : Rat := ((3324416778444278678658815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G006082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P04AtanP1 : Rat := ((14358388439061309241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G006082P04AtanP2 : Rat := ((206163318566969460515360288421031996081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G006082P04AtanP3 : Rat := ((2960173009870488065713198252478627585103158267675441084521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G006082P04AtanP4 : Rat := ((42503313922545734690487703209712563721073667318942658212306004379951199358561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G006082P04AtanP5 : Rat := ((610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G006082P04AtanP6 : Rat := ((8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G006082P04AtanH6_exact : hsum (-q11EdgeS000G006082P04AtanDown ^ 2) 6 0 = q11EdgeS000G006082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge8 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (-14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P04AtanH5_exact : hsum (-q11EdgeS000G006082P04AtanDown ^ 2) 5 1 = q11EdgeS000G006082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge8 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (-14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14358388439061309241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH6)) = q11EdgeS000G006082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P04AtanDown ^ 2) 5 0 q11EdgeS000G006082P04AtanH6 q11EdgeS000G006082P04AtanH5 q11EdgeS000G006082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e75a57f7f53e514 : q11EdgeS000G006082P04AtanH4 = N3.frac (3324416778444278678658815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanH4_exact : hsum (-q11EdgeS000G006082P04AtanDown ^ 2) 4 2 = q11EdgeS000G006082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge8 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (-14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P04AtanH4 = N3.frac (3324416778444278678658815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2e75a57f7f53e514
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14358388439061309241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-14358388439061309241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH5) = N3.frac (-14358388439061309241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-14358388439061309241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324416778444278678658815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH5)) = N3.frac (3324416778444278678658815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324416778444278678658815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324416778444278678658815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH5)) = q11EdgeS000G006082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P04AtanDown ^ 2) 4 1 q11EdgeS000G006082P04AtanH5 q11EdgeS000G006082P04AtanH4 q11EdgeS000G006082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_730ba1168f08fe4a : q11EdgeS000G006082P04AtanH3 = N3.frac (9042707248112894155975316281367545038242163343759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanH3_exact : hsum (-q11EdgeS000G006082P04AtanDown ^ 2) 3 3 = q11EdgeS000G006082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge8 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (-14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P04AtanH3 = N3.frac (9042707248112894155975316281367545038242163343759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_730ba1168f08fe4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P04AtanH4 = N3.frac (3324416778444278678658815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2e75a57f7f53e514
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14358388439061309241 : Int) * (3324416778444278678658815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-47733267438235772854803009208020839845609415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH4) = N3.frac (-47733267438235772854803009208020839845609415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-47733267438235772854803009208020839845609415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042707248112894155975316281367545038242163343759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH4)) = N3.frac (9042707248112894155975316281367545038242163343759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042707248112894155975316281367545038242163343759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042707248112894155975316281367545038242163343759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH4)) = q11EdgeS000G006082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P04AtanDown ^ 2) 3 2 q11EdgeS000G006082P04AtanH4 q11EdgeS000G006082P04AtanH3 q11EdgeS000G006082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2682f783329e2f4c : q11EdgeS000G006082P04AtanH2 = N3.frac (19130991679787397218341473482010480692134259802467982997153462123939763917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanH2_exact : hsum (-q11EdgeS000G006082P04AtanDown ^ 2) 2 4 = q11EdgeS000G006082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge8 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (-14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P04AtanH2 = N3.frac (19130991679787397218341473482010480692134259802467982997153462123939763917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2682f783329e2f4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P04AtanH3 = N3.frac (9042707248112894155975316281367545038242163343759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_730ba1168f08fe4a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14358388439061309241 : Int) * (9042707248112894155975316281367545038242163343759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-129838703209120085533953644286772412042853677665706751411004886376919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH3) = N3.frac (-129838703209120085533953644286772412042853677665706751411004886376919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-129838703209120085533953644286772412042853677665706751411004886376919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130991679787397218341473482010480692134259802467982997153462123939763917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH3)) = N3.frac (19130991679787397218341473482010480692134259802467982997153462123939763917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130991679787397218341473482010480692134259802467982997153462123939763917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130991679787397218341473482010480692134259802467982997153462123939763917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH3)) = q11EdgeS000G006082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P04AtanDown ^ 2) 2 3 q11EdgeS000G006082P04AtanH3 q11EdgeS000G006082P04AtanH2 q11EdgeS000G006082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_563fccc81f3d169e : q11EdgeS000G006082P04AtanH1 = N3.frac (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanH1_exact : hsum (-q11EdgeS000G006082P04AtanDown ^ 2) 1 5 = q11EdgeS000G006082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge8 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (-14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P04AtanH1 = N3.frac (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_563fccc81f3d169e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P04AtanH2 = N3.frac (19130991679787397218341473482010480692134259802467982997153462123939763917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2682f783329e2f4c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14358388439061309241 : Int) * (19130991679787397218341473482010480692134259802467982997153462123939763917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-274690209762837460777200051963146387464776963908858616872562962433557475281583150418470456997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH2) = N3.frac (-274690209762837460777200051963146387464776963908858616872562962433557475281583150418470456997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-274690209762837460777200051963146387464776963908858616872562962433557475281583150418470456997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH2)) = N3.frac (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH2)) = q11EdgeS000G006082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P04AtanDown ^ 2) 1 4 q11EdgeS000G006082P04AtanH2 q11EdgeS000G006082P04AtanH1 q11EdgeS000G006082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c55d88576a31130 : q11EdgeS000G006082P04AtanH0 = N3.frac (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanH0_exact : hsum (-q11EdgeS000G006082P04AtanDown ^ 2) 0 6 = q11EdgeS000G006082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge8 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (-14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P04AtanH0 = N3.frac (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c55d88576a31130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P04AtanH1 = N3.frac (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_563fccc81f3d169e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14358388439061309241 : Int) * (9636698069511530698344887138330195808167706017262395630792631566079221845949092773398492507713883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-138367454151998799400696741109623802243283138163791259511246523858743975980700651097349119365362782553190761811892803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH1) = N3.frac (-138367454151998799400696741109623802243283138163791259511246523858743975980700651097349119365362782553190761811892803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-138367454151998799400696741109623802243283138163791259511246523858743975980700651097349119365362782553190761811892803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH1)) = N3.frac (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P04AtanDown ^ 2)) * q11EdgeS000G006082P04AtanH1)) = q11EdgeS000G006082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P04AtanDown ^ 2) 0 5 q11EdgeS000G006082P04AtanH1 q11EdgeS000G006082P04AtanH0 q11EdgeS000G006082P04AtanH1_exact hBridge33
theorem q11EdgeS000G006082P04AtanP0_exact : (q11EdgeS000G006082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d4fde941c0c2fb0 : q11EdgeS000G006082P04AtanP1 = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanP1_exact : (q11EdgeS000G006082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P04AtanP1 = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d4fde941c0c2fb0
  have hBridge2 : q11EdgeS000G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge10 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14358388439061309241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04AtanP0 * (q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14358388439061309241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (14358388439061309241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P04AtanP0 * (q11EdgeS000G006082P04AtanDown ^ 2)) = q11EdgeS000G006082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04AtanDown ^ 2) 0 q11EdgeS000G006082P04AtanP0 q11EdgeS000G006082P04AtanP1 q11EdgeS000G006082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ffb615f04ad4b02 : q11EdgeS000G006082P04AtanP2 = N3.frac (206163318566969460515360288421031996081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanP2_exact : (q11EdgeS000G006082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P04AtanP2 = N3.frac (206163318566969460515360288421031996081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ffb615f04ad4b02
  have hBridge2 : q11EdgeS000G006082P04AtanP1 = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d4fde941c0c2fb0
  have hBridge3 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge10 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14358388439061309241 : Int) * (14358388439061309241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (206163318566969460515360288421031996081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04AtanP1 * (q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (206163318566969460515360288421031996081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206163318566969460515360288421031996081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (206163318566969460515360288421031996081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P04AtanP1 * (q11EdgeS000G006082P04AtanDown ^ 2)) = q11EdgeS000G006082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04AtanDown ^ 2) 1 q11EdgeS000G006082P04AtanP1 q11EdgeS000G006082P04AtanP2 q11EdgeS000G006082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32f212dd55c19c9d : q11EdgeS000G006082P04AtanP3 = N3.frac (2960173009870488065713198252478627585103158267675441084521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanP3_exact : (q11EdgeS000G006082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P04AtanP3 = N3.frac (2960173009870488065713198252478627585103158267675441084521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32f212dd55c19c9d
  have hBridge2 : q11EdgeS000G006082P04AtanP2 = N3.frac (206163318566969460515360288421031996081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ffb615f04ad4b02
  have hBridge3 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge10 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206163318566969460515360288421031996081 : Int) * (14358388439061309241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2960173009870488065713198252478627585103158267675441084521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04AtanP2 * (q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (2960173009870488065713198252478627585103158267675441084521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2960173009870488065713198252478627585103158267675441084521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2960173009870488065713198252478627585103158267675441084521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P04AtanP2 * (q11EdgeS000G006082P04AtanDown ^ 2)) = q11EdgeS000G006082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04AtanDown ^ 2) 2 q11EdgeS000G006082P04AtanP2 q11EdgeS000G006082P04AtanP3 q11EdgeS000G006082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c87fb3199f459cc : q11EdgeS000G006082P04AtanP4 = N3.frac (42503313922545734690487703209712563721073667318942658212306004379951199358561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanP4_exact : (q11EdgeS000G006082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P04AtanP4 = N3.frac (42503313922545734690487703209712563721073667318942658212306004379951199358561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c87fb3199f459cc
  have hBridge2 : q11EdgeS000G006082P04AtanP3 = N3.frac (2960173009870488065713198252478627585103158267675441084521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32f212dd55c19c9d
  have hBridge3 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge10 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2960173009870488065713198252478627585103158267675441084521 : Int) * (14358388439061309241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (42503313922545734690487703209712563721073667318942658212306004379951199358561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04AtanP3 * (q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (42503313922545734690487703209712563721073667318942658212306004379951199358561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42503313922545734690487703209712563721073667318942658212306004379951199358561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (42503313922545734690487703209712563721073667318942658212306004379951199358561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P04AtanP3 * (q11EdgeS000G006082P04AtanDown ^ 2)) = q11EdgeS000G006082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04AtanDown ^ 2) 3 q11EdgeS000G006082P04AtanP3 q11EdgeS000G006082P04AtanP4 q11EdgeS000G006082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a50fdb202b8f1767 : q11EdgeS000G006082P04AtanP5 = N3.frac (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanP5_exact : (q11EdgeS000G006082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P04AtanP5 = N3.frac (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a50fdb202b8f1767
  have hBridge2 : q11EdgeS000G006082P04AtanP4 = N3.frac (42503313922545734690487703209712563721073667318942658212306004379951199358561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c87fb3199f459cc
  have hBridge3 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge10 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42503313922545734690487703209712563721073667318942658212306004379951199358561 : Int) * (14358388439061309241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04AtanP4 * (q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P04AtanP4 * (q11EdgeS000G006082P04AtanDown ^ 2)) = q11EdgeS000G006082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04AtanDown ^ 2) 4 q11EdgeS000G006082P04AtanP4 q11EdgeS000G006082P04AtanP5 q11EdgeS000G006082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7e67139b6e145b87 : q11EdgeS000G006082P04AtanP6 = N3.frac (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanP6_exact : (q11EdgeS000G006082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P04AtanP6 = N3.frac (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7e67139b6e145b87
  have hBridge2 : q11EdgeS000G006082P04AtanP5 = N3.frac (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a50fdb202b8f1767
  have hBridge3 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3789246421 : Int) * (3789246421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14358388439061309241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P04AtanDown ^ 2) = (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanDown) := pow_two q11EdgeS000G006082P04AtanDown
  have hBridge10 : (q11EdgeS000G006082P04AtanDown ^ 2) = N3.frac (14358388439061309241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (610279091247274264345235892819661238449335706609541551627913820116893562242423961725992061762201 : Int) * (14358388439061309241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P04AtanP5 * (q11EdgeS000G006082P04AtanDown ^ 2)) = N3.frac (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P04AtanP5 * (q11EdgeS000G006082P04AtanDown ^ 2)) = q11EdgeS000G006082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P04AtanDown ^ 2) 5 q11EdgeS000G006082P04AtanP5 q11EdgeS000G006082P04AtanP6 q11EdgeS000G006082P04AtanP5_exact hBridge19
def q11EdgeS000G006082P04AtanSeries : QI := ⟨((130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Rat) / (45045 * 2 ^ 507)), ((130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G006082P04AtanShifted : QI := ⟨((130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Rat) / (45045 * 2 ^ 507)), ((130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G006082P04AtanPositive : QI := ⟨((562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G006082P04AtanValue : QI := ⟨((1719530453345 : Rat) / 1099511627776), ((1719530453347 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3301e29b026bff79 : q11EdgeS000G006082P04AtanSeries.lo = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b0dacce4d5d958b : q11EdgeS000G006082P04AtanSeries.hi = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanSeries_exact : atser q11EdgeS000G006082P04AtanRatio = q11EdgeS000G006082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P04AtanRatio q11EdgeS000G006082P04AtanDown q11EdgeS000G006082P04AtanUp q11EdgeS000G006082P04AtanH0 q11EdgeS000G006082P04AtanP6 q11EdgeS000G006082P04AtanSeries
    q11EdgeS000G006082P04AtanDown_exact q11EdgeS000G006082P04AtanUp_exact q11EdgeS000G006082P04AtanH0_exact q11EdgeS000G006082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P04AtanDown = N3.frac (3789246421) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082P04AtanUp = N3.frac (7578492843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082P04AtanH0 = N3.frac (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c55d88576a31130
  have hBridge7 : q11EdgeS000G006082P04AtanP6 = N3.frac (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7e67139b6e145b87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3789246421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3789246421 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3789246421 : Int) * (8737650526658287711315599235866738173612239697480253661824702298801672516071240724536130335563913529722724632368627623357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (33109110986088681800090915605978372457304255915471173906241397515124710170337013896477978759225088359255311435571362974487248255297 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanH0) = N3.frac (33109110986088681800090915605978372457304255915471173906241397515124710170337013896477978759225088359255311435571362974487248255297) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3789246421 : Int) * (8762624248365704635319405076655506812602094877418786091110789100342999863419924402961932176505794428872904665799441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (33203742571687561388527165878566109839593605711361568913906137512960522104867437364014063299069321825368393068754732913050661 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanP6) = N3.frac (33203742571687561388527165878566109839593605711361568913906137512960522104867437364014063299069321825368393068754732913050661) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33203742571687561388527165878566109839593605711361568913906137512960522104867437364014063299069321825368393068754732913050661 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (33203742571687561388527165878566109839593605711361568913906137512960522104867437364014063299069321825368393068754732913050661 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanP6) / (13 : Rat)) = N3.frac (33203742571687561388527165878566109839593605711361568913906137512960522104867437364014063299069321825368393068754732913050661) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33109110986088681800090915605978372457304255915471173906241397515124710170337013896477978759225088359255311435571362974487248255297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (33203742571687561388527165878566109839593605711361568913906137512960522104867437364014063299069321825368393068754732913050661 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanH0) - ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanP6) / (13 : Rat))) = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33109110986088681800090915605978372457304255915471173906241397515124710170337013896477978759225088359255311435571362974487248255297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (33203742571687561388527165878566109839593605711361568913906137512960522104867437364014063299069321825368393068754732913050661 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130085992190599194140430572013222483987074964653195633489452923286434780198915028701359459781747540118887680406642391200945830923713334814087240134205036749 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanH0) + ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanP6) / (13 : Rat))) = N3.frac (130085992190599194140430572013222483987074964653195633489452923286434780198915028701359459781747540118887680406642391200945830923713334814087240134205036749) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7578492843 : Int) * 549755813888 - (3789246421 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G006082P04AtanUp - q11EdgeS000G006082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((130085992190599194140430572013222483987074964653195633489452923286434780198915028701359459781747540118887680406642391200945830923713334814087240134205036749 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanH0) + ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P04AtanUp - q11EdgeS000G006082P04AtanDown)) = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P04AtanSeries.lo = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3301e29b026bff79
  have hBridge52 : q11EdgeS000G006082P04AtanSeries.hi = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b0dacce4d5d958b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanH0) - ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanP6) / (13 : Rat))) = q11EdgeS000G006082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanH0) + ((q11EdgeS000G006082P04AtanDown * q11EdgeS000G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P04AtanUp - q11EdgeS000G006082P04AtanDown)) = q11EdgeS000G006082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_091ad0558e29b002 : q11EdgeS000G006082P04AtanShifted.lo = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e340f4b142731e8 : q11EdgeS000G006082P04AtanShifted.hi = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanShifted_exact : atanS q11EdgeS000G006082P04AtanReduced = q11EdgeS000G006082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P04AtanReduced q11EdgeS000G006082P04AtanRatio q11EdgeS000G006082P04AtanIndex q11EdgeS000G006082P04AtanSeries q11EdgeS000G006082P04AtanShifted
    q11EdgeS000G006082P04AtanIndex_exact q11EdgeS000G006082P04AtanRatio_exact q11EdgeS000G006082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P04AtanSeries.lo = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3301e29b026bff79
  have hBridge5 : q11EdgeS000G006082P04AtanSeries.hi = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b0dacce4d5d958b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P04AtanSeries.lo) = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P04AtanSeries.hi) = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P04AtanShifted.lo = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_091ad0558e29b002
  have hBridge17 : q11EdgeS000G006082P04AtanShifted.hi = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e340f4b142731e8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P04AtanSeries.lo) = q11EdgeS000G006082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P04AtanSeries.hi) = q11EdgeS000G006082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff8c428a47f70d8d : q11EdgeS000G006082P04AtanPositive.lo = N3.frac (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bff09ddb5e36a63 : q11EdgeS000G006082P04AtanPositive.hi = N3.frac (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P04AtanPositive_exact : atanP q11EdgeS000G006082P04AtanMagnitude = q11EdgeS000G006082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P04AtanMagnitude q11EdgeS000G006082P04AtanReduced q11EdgeS000G006082P04AtanShifted q11EdgeS000G006082P04AtanPositive
    q11EdgeS000G006082P04AtanReduced_exact q11EdgeS000G006082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P04AtanMagnitude = N3.frac (8281888127641131656059) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (8281888127641131656059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8224804393091131656058 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P04AtanShifted.lo = N3.frac (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_091ad0558e29b002
  have hBridge24 : q11EdgeS000G006082P04AtanShifted.hi = N3.frac (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e340f4b142731e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (130085992207764619366136610839221513188250889487478544052971432257437065995585545055746220323534550423147323453626571390443360382737438093441920409061218509 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P04AtanShifted.hi) = N3.frac (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (130085992190599194140430571783120547965280164230702373950989782098051092619179356127989926816931121932156339474024932538395430673910370847616941046763956019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P04AtanShifted.lo) = N3.frac (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P04AtanPositive.lo = N3.frac (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff8c428a47f70d8d
  have hBridge46 : q11EdgeS000G006082P04AtanPositive.hi = N3.frac (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bff09ddb5e36a63
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P04AtanShifted.hi) = q11EdgeS000G006082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P04AtanShifted.lo) = q11EdgeS000G006082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P04AtanValue_exact : atanI q11EdgeS000G006082P04AtanArgument = q11EdgeS000G006082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P04AtanArgument q11EdgeS000G006082P04AtanMagnitude q11EdgeS000G006082P04AtanPositive q11EdgeS000G006082P04AtanValue
    q11EdgeS000G006082P04AtanMagnitude_exact q11EdgeS000G006082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P04AtanArgument = N3.frac (8281888127641131656059) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (8281888127641131656059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281888127641131656059 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P04AtanPositive.lo = N3.frac (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff8c428a47f70d8d
  have hBridge10 : q11EdgeS000G006082P04AtanPositive.hi = N3.frac (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bff09ddb5e36a63
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719530453345 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76914325192305079758246888861302271714342749337131226830584684885930911167545298209752823862961478749819786157172922512626773271175102989251070806682705742201263275114496 rfl
  have hInt13 : (562982014088090352077470078140802164300564253088863133431308554570837266757218028455415141920706200780483227039787776745884896000017540817788141397925680351155485100882471 : Int) * 1099511627776 < ((1719530453345 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 283070733237093627601968272011742659466317995203908454424969171744660755968803738227544298473025710602869888370478306487886389133877161488500842096792494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P04AtanPositive.lo) = N3.frac (1719530453345) 1099511627776 := root129_rdn_cert (1719530453345 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719530453347 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76914327171343872427567455693794582236245279433372725333310186501620244975097799427403102148670003432034883593316691377801861755092133383965755968931647210190240871350271 rfl
  have hInt17 : (562982014088417756582628959561185946877415277113610593997665304684827140253835576427528295673918071170398880284135285455176724379614321042033889952304328790739374059931097 : Int) * 1099511627776 ≤ (1719530453347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 283070731258054834932647705179250348944415465107666955922243670128971422161251237009894020187317185920654790934334537622711300649960131093786156934543552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G006082P04AtanPositive.hi) = N3.frac (1719530453347) 1099511627776 := root129_rup_cert (1719530453347 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P04AtanValue.lo = N3.frac (1719530453345) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082P04AtanValue.hi = N3.frac (1719530453347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719530453345 : Int) * 1099511627776 = (1719530453345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P04AtanPositive.lo) = q11EdgeS000G006082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719530453347 : Int) * 1099511627776 = (1719530453347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P04AtanPositive.hi) = q11EdgeS000G006082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P04 : EV := ⟨⟨((-882514089635 : Rat) / 1099511627776), ((-441257044201 : Rat) / 549755813888)⟩, ⟨((554848711175 : Rat) / 1099511627776), ((1109697423837 : Rat) / 2199023255552)⟩, ⟨((1719530453345 : Rat) / 1099511627776), ((1719530453347 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082P04AtU_exact : edge q11EdgeS000G006082P04U q11EdgeS000G006082Y = q11EdgeS000G006082P04 := by
  refine q11Edge082_exact q11EdgeS000G006082P04U q11EdgeS000G006082Y q11EdgeS000G006082P04LogArgument q11EdgeS000G006082P04AtanArgument q11EdgeS000G006082P04LogValue q11EdgeS000G006082P04AtanValue q11EdgeS000G006082P04
    q11EdgeS000G006082P04LogArgument_exact q11EdgeS000G006082P04AtanArgument_exact q11EdgeS000G006082P04LogValue_exact q11EdgeS000G006082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P04U = N3.frac (8281888127641131656059) (5000124275004297205000) := rfl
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
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (8281888127641131656059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281888127641131656059 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P04LogValue.lo = N3.frac (554848711175) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082P04LogValue.hi = N3.frac (1109697423837) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554848711175 : Int) * (1099511627776 : Int) = (554848711175 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.lo) = N3.frac (554848711175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109697423837 : Int) * (2199023255552 : Int) = (1109697423837 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.hi) = N3.frac (1109697423837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P04AtanValue.lo = N3.frac (1719530453345) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082P04AtanValue.hi = N3.frac (1719530453347) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554848711175 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544662916601 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544662916601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281888127641131656059 : Int) * (-544662916601 : Int) * (5497694780692266689264437166080000 : Int) = (-4510837342564213734041324133335459 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4510837342564213734041324133335459) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1719530453345 : Int) * (8590148094831666701975683072 : Int) = (153370656170917405577734375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.lo) = N3.frac (153370656170917405577734375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4510837342564213734041324133335459 : Int) * 8590148094831666701975683072 + (153370656170917405577734375 : Int) * 5497694780692266689264437166080000) * (5497694780692266689264437166080000 : Int) = (-4412680122614826594471574133335459 : Int) * 5497694780692266689264437166080000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.lo)) = N3.frac (-4412680122614826594471574133335459) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109697423837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089325831715 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089325831715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199077912276906675705774866432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281888127641131656059 : Int) * (-1089325831715 : Int) * (2199077912276906675705774866432000 : Int) = (-1804334934562651964456057098822237 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1804334934562651964456057098822237) (2199077912276906675705774866432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1719530453347 : Int) * (8590148094831666701975683072 : Int) = (153370656171095792248203125 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.hi) = N3.frac (153370656171095792248203125) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199077912276906675705774866432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199077912276906675705774866432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1804334934562651964456057098822237 : Int) * 8590148094831666701975683072 + (153370656171095792248203125 : Int) * 2199077912276906675705774866432000) * (2199077912276906675705774866432000 : Int) = (-1765072046582851441640517098822237 : Int) * 2199077912276906675705774866432000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.hi)) = N3.frac (-1765072046582851441640517098822237) (2199077912276906675705774866432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497694780692266689264437166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-882514089635 : Int) * 5497694780692266689264437166080000 ≤ (-4412680122614826594471574133335459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2699454001425075499023512230690816 rfl
  have hInt80 : (-4412680122614826594471574133335459 : Int) * 1099511627776 < ((-882514089635 : Int)+1) * 5497694780692266689264437166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2798240779267191190240924935389183 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.lo))) = N3.frac (-882514089635) 1099511627776 := root129_rdn_cert (-882514089635 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199077912276906675705774866432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-882514088402 : Int)-1) * 2199077912276906675705774866432000 < (-1765072046582851441640517098822237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9973433829731586708852441087 rfl
  have hInt84 : (-1765072046582851441640517098822237 : Int) * 1099511627776 ≤ (-882514088402 : Int) * 2199077912276906675705774866432000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2199067938843076944119066013990912 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.hi))) = N3.frac (-882514088402) 1099511627776 := root129_rup_cert (-882514088402 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P04.g.lo = N3.frac (-882514089635) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-882514089635 : Int) * 1099511627776 = (-882514089635 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.lo))) = q11EdgeS000G006082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P04.g.hi = N3.frac (-441257044201) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-882514088402 : Int) * 549755813888 = (-441257044201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P04AtanValue.hi))) = q11EdgeS000G006082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P04.l.lo = N3.frac (554848711175) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554848711175 : Int) * 1099511627776 = (554848711175 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.lo) = q11EdgeS000G006082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P04.l.hi = N3.frac (1109697423837) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109697423837 : Int) * 2199023255552 = (1109697423837 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P04LogValue.hi) = q11EdgeS000G006082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P04.a.lo = N3.frac (1719530453345) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719530453345 : Int) * 1099511627776 = (1719530453345 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082P04AtanValue.lo = q11EdgeS000G006082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P04.a.hi = N3.frac (1719530453347) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719530453347 : Int) * 1099511627776 = (1719530453347 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082P04AtanValue.hi = q11EdgeS000G006082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P04_exact : edge (q11EdgeS000G006082X - pinnedEdge 4) q11EdgeS000G006082Y = q11EdgeS000G006082P04 := by
  rw [q11EdgeS000G006082P04U_exact]
  exact q11EdgeS000G006082P04AtU_exact

end Li2Lean.P0.Q11Data
end
