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
def q11EdgeS000G006082P08U : Rat := ((5781825990138983053559 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082P08LogArgument : Rat := ((33432770332996806626195792685996583862566481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082P08AtanArgument : Rat := ((5781825990138983053559 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082P08U_exact : q11EdgeS000G006082X - pinnedEdge 8 = q11EdgeS000G006082P08U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (40 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (5781825990138983053559 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 8) = N3.frac (5781825990138983053559) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P08U = N3.frac (5781825990138983053559) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5781825990138983053559 : Int) * 5000124275004297205000 = (5781825990138983053559 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 8) = q11EdgeS000G006082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P08LogArgument_exact : q11EdgeS000G006082P08U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P08LogArgument := by
  have hBridge1 : q11EdgeS000G006082P08U = N3.frac (5781825990138983053559) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5781825990138983053559 : Int) * (5781825990138983053559 : Int) * (25001242765487248743070321215970812025000000 : Int) = (33429511780246631762493292685996583862566481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082P08U * q11EdgeS000G006082P08U) = N3.frac (33429511780246631762493292685996583862566481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08U ^ 2) = (q11EdgeS000G006082P08U * q11EdgeS000G006082P08U) := pow_two q11EdgeS000G006082P08U
  have hBridge8 : (q11EdgeS000G006082P08U ^ 2) = N3.frac (33429511780246631762493292685996583862566481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33429511780246631762493292685996583862566481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (33432770332996806626195792685996583862566481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P08U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (33432770332996806626195792685996583862566481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P08LogArgument = N3.frac (33432770332996806626195792685996583862566481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33432770332996806626195792685996583862566481 : Int) * 25001242765487248743070321215970812025000000 = (33432770332996806626195792685996583862566481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082P08U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P08AtanArgument_exact : q11EdgeS000G006082P08U / q11EdgeS000G006082Y = q11EdgeS000G006082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P08U = N3.frac (5781825990138983053559) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5781825990138983053559 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (5781825990138983053559 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P08U / q11EdgeS000G006082Y) = N3.frac (5781825990138983053559) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P08AtanArgument = N3.frac (5781825990138983053559) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5781825990138983053559 : Int) * 57083734550000000000 = (5781825990138983053559 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P08U / q11EdgeS000G006082Y) = q11EdgeS000G006082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P08LogK : Int := 1
def q11EdgeS000G006082P08LogDown : Rat := ((735157849445 : Rat) / 1099511627776)
def q11EdgeS000G006082P08LogUp : Rat := ((367578924723 : Rat) / 549755813888)
def q11EdgeS000G006082P08LogY : Rat := ((-364353778331 : Rat) / 1834669477221)
theorem q11EdgeS000G006082P08LogK_exact : logRed q11EdgeS000G006082P08LogArgument = q11EdgeS000G006082P08LogK := by
  have hBridge1 : q11EdgeS000G006082P08LogArgument = N3.frac (33432770332996806626195792685996583862566481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3969679991716785390802301865690792893408079 : Int) * 33432770332996806626195792685996583862566481 + (5308432092894539949270771995247891247437112 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P08LogArgument.num = (33432770332996806626195792685996583862566481 : Int) ∧ q11EdgeS000G006082P08LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-3969679991716785390802301865690792893408079) (5308432092894539949270771995247891247437112) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33432770332996806626195792685996583862566481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33432770332996806626195792685996583862566481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33432770332996806626195792685996583862566481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33432770332996806626195792685996583862566481 : Int) * 1 * (25001242765487248743070321215970812025000000 : Int) = (33432770332996806626195792685996583862566481 : Int) * 25001242765487248743070321215970812025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P08LogArgument / pow2z (0 : Int)) = N3.frac (33432770332996806626195792685996583862566481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt41 : (4 : Int) * 25001242765487248743070321215970812025000000 < (33432770332996806626195792685996583862566481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293339937041424906306093194106503487699442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G006082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33432770332996806626195792685996583862566481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G006082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G006082P08LogDown_exact : rdn (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK) = q11EdgeS000G006082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogArgument = N3.frac (33432770332996806626195792685996583862566481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50002485530974497486140642431941624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33432770332996806626195792685996583862566481 : Int) * 1 * (50002485530974497486140642431941624050000000 : Int) = (33432770332996806626195792685996583862566481 : Int) * 25001242765487248743070321215970812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK) = N3.frac (33432770332996806626195792685996583862566481) (50002485530974497486140642431941624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50002485530974497486140642431941624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735157849445 : Int) * 50002485530974497486140642431941624050000000 ≤ (33432770332996806626195792685996583862566481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38539910727725395585820051127073845076176256 rfl
  have hInt18 : (33432770332996806626195792685996583862566481 : Int) * 1099511627776 < ((735157849445 : Int)+1) * 50002485530974497486140642431941624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11462574803249101900320591304867778973823743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK)) = N3.frac (735157849445) 1099511627776 := root129_rdn_cert (735157849445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P08LogDown = N3.frac (735157849445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735157849445 : Int) * 1099511627776 = (735157849445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK)) = q11EdgeS000G006082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P08LogUp_exact : rup (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK) = q11EdgeS000G006082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogArgument = N3.frac (33432770332996806626195792685996583862566481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50002485530974497486140642431941624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33432770332996806626195792685996583862566481 : Int) * 1 * (50002485530974497486140642431941624050000000 : Int) = (33432770332996806626195792685996583862566481 : Int) * 25001242765487248743070321215970812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK) = N3.frac (33432770332996806626195792685996583862566481) (50002485530974497486140642431941624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50002485530974497486140642431941624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735157849446 : Int)-1) * 50002485530974497486140642431941624050000000 < (33432770332996806626195792685996583862566481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38539910727725395585820051127073845076176255 rfl
  have hInt18 : (33432770332996806626195792685996583862566481 : Int) * 1099511627776 ≤ (735157849446 : Int) * 50002485530974497486140642431941624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11462574803249101900320591304867778973823744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK)) = N3.frac (735157849446) 1099511627776 := root129_rup_cert (735157849446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P08LogUp = N3.frac (367578924723) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735157849446 : Int) * 549755813888 = (367578924723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P08LogArgument / pow2z q11EdgeS000G006082P08LogK)) = q11EdgeS000G006082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P08LogY_exact : logCoordinate q11EdgeS000G006082P08LogDown = q11EdgeS000G006082P08LogY := by
  have hBridge1 : q11EdgeS000G006082P08LogDown = N3.frac (735157849445) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735157849445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364353778331 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P08LogDown - (1 : Rat)) = N3.frac (-364353778331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735157849445 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834669477221 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P08LogDown + (1 : Rat)) = N3.frac (1834669477221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364353778331 : Int) * 1099511627776 * (1834669477221 : Int) = (-364353778331 : Int) * 1099511627776 * (1834669477221 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P08LogDown - (1 : Rat)) / (q11EdgeS000G006082P08LogDown + (1 : Rat))) = N3.frac (-364353778331) (1834669477221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P08LogDown = ((q11EdgeS000G006082P08LogDown - (1 : Rat)) / (q11EdgeS000G006082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P08LogDown = N3.frac (-364353778331) (1834669477221) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt23 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364353778331 : Int) * 1834669477221 = (-364353778331 : Int) * 1834669477221 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P08LogDown = q11EdgeS000G006082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P08LogH0 : Rat := ((8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852 : Rat) / 7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685)
def q11EdgeS000G006082P08LogH1 : Rat := ((803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847 : Rat) / 2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285)
def q11EdgeS000G006082P08LogH2 : Rat := ((143899882577632697038942641057221060913583899972635755025905387282834020832 : Rat) / 699179119044093762489012458011455488774209624788185616069849190316228070885)
def q11EdgeS000G006082P08LogH3 : Rat := ((6122706199750214630631854360923602118046474206571 : Rat) / 41543470446051187686055637174764341910153621514697)
def q11EdgeS000G006082P08LogH4 : Rat := ((1415589484413586340111900 : Rat) / 12342044332370050605570417)
def q11EdgeS000G006082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P08LogP1 : Rat := ((132753675784075485145561 : Rat) / 3366012090646377437882841)
def q11EdgeS000G006082P08LogP2 : Rat := ((17623538434183429875736631779596848365358004721 : Rat) / 11330037394377596641651537411299365975496442231281)
def q11EdgeS000G006082P08LogP3 : Rat := ((2339589507459780387872644437663135169914929662389531270160241210193481 : Rat) / 38137042856950568863037043164261208478593252261173760876537228562703349321)
def q11EdgeS000G006082P08LogP4 : Rat := ((310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841 : Rat) / 128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961)
def q11EdgeS000G006082P08LogP5 : Rat := ((41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801 : Rat) / 432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201)
def q11EdgeS000G006082P08LogP6 : Rat := ((5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361 : Rat) / 1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041)
theorem q11EdgeS000G006082P08LogH6_exact : hsum (q11EdgeS000G006082P08LogY ^ 2) 6 0 = q11EdgeS000G006082P08LogH6 := by
  have hBridge1 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt2 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge6 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge8 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P08LogH5_exact : hsum (q11EdgeS000G006082P08LogY ^ 2) 5 1 = q11EdgeS000G006082P08LogH5 := by
  have hBridge1 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt2 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge6 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge8 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132753675784075485145561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3366012090646377437882841 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH6)) = q11EdgeS000G006082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 5 0 q11EdgeS000G006082P08LogH6 q11EdgeS000G006082P08LogH5 q11EdgeS000G006082P08LogH6_exact hBridge32
theorem q11EdgeS000G006082P08LogH4_exact : hsum (q11EdgeS000G006082P08LogY ^ 2) 4 2 = q11EdgeS000G006082P08LogH4 := by
  have hBridge1 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt2 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge6 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge8 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogH4 = N3.frac (1415589484413586340111900) (12342044332370050605570417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37026132997110151816711251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132753675784075485145561 : Int) * (1 : Int) * (37026132997110151816711251 : Int) = (132753675784075485145561 : Int) * 3366012090646377437882841 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH5) = N3.frac (132753675784075485145561) (37026132997110151816711251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37026132997110151816711251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12342044332370050605570417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37026132997110151816711251 + (132753675784075485145561 : Int) * 9) * (12342044332370050605570417 : Int) = (1415589484413586340111900 : Int) * 9 * 37026132997110151816711251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH5)) = N3.frac (1415589484413586340111900) (12342044332370050605570417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12342044332370050605570417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12342044332370050605570417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1415589484413586340111900 : Int) * 12342044332370050605570417 = (1415589484413586340111900 : Int) * 12342044332370050605570417 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH5)) = q11EdgeS000G006082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 4 1 q11EdgeS000G006082P08LogH5 q11EdgeS000G006082P08LogH4 q11EdgeS000G006082P08LogH5_exact hBridge32
theorem q11EdgeS000G006082P08LogH3_exact : hsum (q11EdgeS000G006082P08LogY ^ 2) 3 3 = q11EdgeS000G006082P08LogH3 := by
  have hBridge1 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt2 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge6 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge8 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogH3 = N3.frac (6122706199750214630631854360923602118046474206571) (41543470446051187686055637174764341910153621514697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P08LogH4 = N3.frac (1415589484413586340111900) (12342044332370050605570417) := rfl
  have hInt19 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12342044332370050605570417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41543470446051187686055637174764341910153621514697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132753675784075485145561 : Int) * (1415589484413586340111900 : Int) * (41543470446051187686055637174764341910153621514697 : Int) = (187924707457187818338191907385838988024528275900 : Int) * 3366012090646377437882841 * 12342044332370050605570417 := rfl
  have hBridge23 : ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH4) = N3.frac (187924707457187818338191907385838988024528275900) (41543470446051187686055637174764341910153621514697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41543470446051187686055637174764341910153621514697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41543470446051187686055637174764341910153621514697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41543470446051187686055637174764341910153621514697 + (187924707457187818338191907385838988024528275900 : Int) * 7) * (41543470446051187686055637174764341910153621514697 : Int) = (6122706199750214630631854360923602118046474206571 : Int) * 7 * 41543470446051187686055637174764341910153621514697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH4)) = N3.frac (6122706199750214630631854360923602118046474206571) (41543470446051187686055637174764341910153621514697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41543470446051187686055637174764341910153621514697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41543470446051187686055637174764341910153621514697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6122706199750214630631854360923602118046474206571 : Int) * 41543470446051187686055637174764341910153621514697 = (6122706199750214630631854360923602118046474206571 : Int) * 41543470446051187686055637174764341910153621514697 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH4)) = q11EdgeS000G006082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 3 2 q11EdgeS000G006082P08LogH4 q11EdgeS000G006082P08LogH3 q11EdgeS000G006082P08LogH4_exact hBridge32
theorem q11EdgeS000G006082P08LogH2_exact : hsum (q11EdgeS000G006082P08LogY ^ 2) 2 4 = q11EdgeS000G006082P08LogH2 := by
  have hBridge1 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt2 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge6 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge8 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogH2 = N3.frac (143899882577632697038942641057221060913583899972635755025905387282834020832) (699179119044093762489012458011455488774209624788185616069849190316228070885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P08LogH3 = N3.frac (6122706199750214630631854360923602118046474206571) (41543470446051187686055637174764341910153621514697) := rfl
  have hInt19 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41543470446051187686055637174764341910153621514697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139835823808818752497802491602291097754841924957637123213969838063245614177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132753675784075485145561 : Int) * (6122706199750214630631854360923602118046474206571 : Int) * (139835823808818752497802491602291097754841924957637123213969838063245614177 : Int) = (812811753762788908228029890985992631748395002999726362387109843917681331 : Int) * 3366012090646377437882841 * 41543470446051187686055637174764341910153621514697 := rfl
  have hBridge23 : ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH3) = N3.frac (812811753762788908228029890985992631748395002999726362387109843917681331) (139835823808818752497802491602291097754841924957637123213969838063245614177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139835823808818752497802491602291097754841924957637123213969838063245614177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (699179119044093762489012458011455488774209624788185616069849190316228070885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139835823808818752497802491602291097754841924957637123213969838063245614177 + (812811753762788908228029890985992631748395002999726362387109843917681331 : Int) * 5) * (699179119044093762489012458011455488774209624788185616069849190316228070885 : Int) = (143899882577632697038942641057221060913583899972635755025905387282834020832 : Int) * 5 * 139835823808818752497802491602291097754841924957637123213969838063245614177 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH3)) = N3.frac (143899882577632697038942641057221060913583899972635755025905387282834020832) (699179119044093762489012458011455488774209624788185616069849190316228070885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (699179119044093762489012458011455488774209624788185616069849190316228070885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (699179119044093762489012458011455488774209624788185616069849190316228070885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143899882577632697038942641057221060913583899972635755025905387282834020832 : Int) * 699179119044093762489012458011455488774209624788185616069849190316228070885 = (143899882577632697038942641057221060913583899972635755025905387282834020832 : Int) * 699179119044093762489012458011455488774209624788185616069849190316228070885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH3)) = q11EdgeS000G006082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 2 3 q11EdgeS000G006082P08LogH3 q11EdgeS000G006082P08LogH2 q11EdgeS000G006082P08LogH3_exact hBridge32
theorem q11EdgeS000G006082P08LogH1_exact : hsum (q11EdgeS000G006082P08LogY ^ 2) 1 5 = q11EdgeS000G006082P08LogH1 := by
  have hBridge1 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt2 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge6 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge8 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogH1 = N3.frac (803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847) (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P08LogH2 = N3.frac (143899882577632697038942641057221060913583899972635755025905387282834020832) (699179119044093762489012458011455488774209624788185616069849190316228070885) := rfl
  have hInt19 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (699179119044093762489012458011455488774209624788185616069849190316228070885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132753675784075485145561 : Int) * (143899882577632697038942641057221060913583899972635755025905387282834020832 : Int) * (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) = (19103238357077583576527871605101789311484166005162790222966712778289267915701288736627106426326752 : Int) * 3366012090646377437882841 * 699179119044093762489012458011455488774209624788185616069849190316228070885 := rfl
  have hBridge23 : ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH2) = N3.frac (19103238357077583576527871605101789311484166005162790222966712778289267915701288736627106426326752) (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 + (19103238357077583576527871605101789311484166005162790222966712778289267915701288736627106426326752 : Int) * 3) * (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) = (803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847 : Int) * 3 * 2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH2)) = N3.frac (803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847) (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847 : Int) * 2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 = (803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847 : Int) * 2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH2)) = q11EdgeS000G006082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 1 4 q11EdgeS000G006082P08LogH2 q11EdgeS000G006082P08LogH1 q11EdgeS000G006082P08LogH2_exact hBridge32
theorem q11EdgeS000G006082P08LogH0_exact : hsum (q11EdgeS000G006082P08LogY ^ 2) 0 6 = q11EdgeS000G006082P08LogH0 := by
  have hBridge1 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt2 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge6 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge8 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P08LogH0 = N3.frac (8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852) (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P08LogH1 = N3.frac (803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847) (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285) := rfl
  have hInt19 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132753675784075485145561 : Int) * (803585027767045068650030416487941098761792779387877369220113961056374707877747104951317015784054847 : Int) * (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) = (106678866241123597256073796095984515354467432169691738458215282401304368159419498609202870810808824224266840562668602584167 : Int) * 3366012090646377437882841 * 2353445368229902455220507634648517928350925840148143736991441744834256319886137448644069728073184285 := rfl
  have hBridge23 : ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH1) = N3.frac (106678866241123597256073796095984515354467432169691738458215282401304368159419498609202870810808824224266840562668602584167) (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 + (106678866241123597256073796095984515354467432169691738458215282401304368159419498609202870810808824224266840562668602584167 : Int) * 1) * (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) = (8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852 : Int) * 1 * 7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH1)) = N3.frac (8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852) (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852 : Int) * 7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 = (8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852 : Int) * 7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P08LogY ^ 2) * q11EdgeS000G006082P08LogH1)) = q11EdgeS000G006082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 0 5 q11EdgeS000G006082P08LogH1 q11EdgeS000G006082P08LogH0 q11EdgeS000G006082P08LogH1_exact hBridge32
theorem q11EdgeS000G006082P08LogP0_exact : (q11EdgeS000G006082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P08LogP0 := by
  have hBridge1 : q11EdgeS000G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P08LogP1_exact : (q11EdgeS000G006082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P08LogP1 := by
  have hBridge1 : q11EdgeS000G006082P08LogP1 = N3.frac (132753675784075485145561) (3366012090646377437882841) := rfl
  have hBridge2 : q11EdgeS000G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt4 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge8 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge10 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132753675784075485145561 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1 * 3366012090646377437882841 := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogP0 * (q11EdgeS000G006082P08LogY ^ 2)) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132753675784075485145561 : Int) * 3366012090646377437882841 = (132753675784075485145561 : Int) * 3366012090646377437882841 := rfl
  have hBridge19 : (q11EdgeS000G006082P08LogP0 * (q11EdgeS000G006082P08LogY ^ 2)) = q11EdgeS000G006082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 0 q11EdgeS000G006082P08LogP0 q11EdgeS000G006082P08LogP1 q11EdgeS000G006082P08LogP0_exact hBridge19
theorem q11EdgeS000G006082P08LogP2_exact : (q11EdgeS000G006082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P08LogP2 := by
  have hBridge1 : q11EdgeS000G006082P08LogP2 = N3.frac (17623538434183429875736631779596848365358004721) (11330037394377596641651537411299365975496442231281) := rfl
  have hBridge2 : q11EdgeS000G006082P08LogP1 = N3.frac (132753675784075485145561) (3366012090646377437882841) := rfl
  have hBridge3 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt4 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge8 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge10 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge9.trans hBridge8
  have hInt11 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11330037394377596641651537411299365975496442231281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132753675784075485145561 : Int) * (132753675784075485145561 : Int) * (11330037394377596641651537411299365975496442231281 : Int) = (17623538434183429875736631779596848365358004721 : Int) * 3366012090646377437882841 * 3366012090646377437882841 := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogP1 * (q11EdgeS000G006082P08LogY ^ 2)) = N3.frac (17623538434183429875736631779596848365358004721) (11330037394377596641651537411299365975496442231281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11330037394377596641651537411299365975496442231281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11330037394377596641651537411299365975496442231281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17623538434183429875736631779596848365358004721 : Int) * 11330037394377596641651537411299365975496442231281 = (17623538434183429875736631779596848365358004721 : Int) * 11330037394377596641651537411299365975496442231281 := rfl
  have hBridge19 : (q11EdgeS000G006082P08LogP1 * (q11EdgeS000G006082P08LogY ^ 2)) = q11EdgeS000G006082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 1 q11EdgeS000G006082P08LogP1 q11EdgeS000G006082P08LogP2 q11EdgeS000G006082P08LogP1_exact hBridge19
theorem q11EdgeS000G006082P08LogP3_exact : (q11EdgeS000G006082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P08LogP3 := by
  have hBridge1 : q11EdgeS000G006082P08LogP3 = N3.frac (2339589507459780387872644437663135169914929662389531270160241210193481) (38137042856950568863037043164261208478593252261173760876537228562703349321) := rfl
  have hBridge2 : q11EdgeS000G006082P08LogP2 = N3.frac (17623538434183429875736631779596848365358004721) (11330037394377596641651537411299365975496442231281) := rfl
  have hBridge3 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt4 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge8 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge10 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge9.trans hBridge8
  have hInt11 : (11330037394377596641651537411299365975496442231281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38137042856950568863037043164261208478593252261173760876537228562703349321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17623538434183429875736631779596848365358004721 : Int) * (132753675784075485145561 : Int) * (38137042856950568863037043164261208478593252261173760876537228562703349321 : Int) = (2339589507459780387872644437663135169914929662389531270160241210193481 : Int) * 11330037394377596641651537411299365975496442231281 * 3366012090646377437882841 := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogP2 * (q11EdgeS000G006082P08LogY ^ 2)) = N3.frac (2339589507459780387872644437663135169914929662389531270160241210193481) (38137042856950568863037043164261208478593252261173760876537228562703349321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38137042856950568863037043164261208478593252261173760876537228562703349321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38137042856950568863037043164261208478593252261173760876537228562703349321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2339589507459780387872644437663135169914929662389531270160241210193481 : Int) * 38137042856950568863037043164261208478593252261173760876537228562703349321 = (2339589507459780387872644437663135169914929662389531270160241210193481 : Int) * 38137042856950568863037043164261208478593252261173760876537228562703349321 := rfl
  have hBridge19 : (q11EdgeS000G006082P08LogP2 * (q11EdgeS000G006082P08LogY ^ 2)) = q11EdgeS000G006082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 2 q11EdgeS000G006082P08LogP2 q11EdgeS000G006082P08LogP3 q11EdgeS000G006082P08LogP2_exact hBridge19
theorem q11EdgeS000G006082P08LogP4_exact : (q11EdgeS000G006082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P08LogP4 := by
  have hBridge1 : q11EdgeS000G006082P08LogP4 = N3.frac (310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841) (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961) := rfl
  have hBridge2 : q11EdgeS000G006082P08LogP3 = N3.frac (2339589507459780387872644437663135169914929662389531270160241210193481) (38137042856950568863037043164261208478593252261173760876537228562703349321) := rfl
  have hBridge3 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt4 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge8 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge10 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge9.trans hBridge8
  have hInt11 : (38137042856950568863037043164261208478593252261173760876537228562703349321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339589507459780387872644437663135169914929662389531270160241210193481 : Int) * (132753675784075485145561 : Int) * (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 : Int) = (310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841 : Int) * 38137042856950568863037043164261208478593252261173760876537228562703349321 * 3366012090646377437882841 := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogP3 * (q11EdgeS000G006082P08LogY ^ 2)) = N3.frac (310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841) (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841 : Int) * 128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 = (310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841 : Int) * 128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 := rfl
  have hBridge19 : (q11EdgeS000G006082P08LogP3 * (q11EdgeS000G006082P08LogY ^ 2)) = q11EdgeS000G006082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 3 q11EdgeS000G006082P08LogP3 q11EdgeS000G006082P08LogP4 q11EdgeS000G006082P08LogP3_exact hBridge19
theorem q11EdgeS000G006082P08LogP5_exact : (q11EdgeS000G006082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P08LogP5 := by
  have hBridge1 : q11EdgeS000G006082P08LogP5 = N3.frac (41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801) (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201) := rfl
  have hBridge2 : q11EdgeS000G006082P08LogP4 = N3.frac (310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841) (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961) := rfl
  have hBridge3 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt4 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge8 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge10 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge9.trans hBridge8
  have hInt11 : (128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310589106941140539286010394978174504560361322011009059888134925700271779607910429710258287841 : Int) * (132753675784075485145561 : Int) * (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 : Int) = (41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801 : Int) * 128369747357994679375664052799010068819141409462626022017715004263686708357425679016949257894900961 * 3366012090646377437882841 := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogP4 * (q11EdgeS000G006082P08LogY ^ 2)) = N3.frac (41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801) (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801 : Int) * 432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 = (41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801 : Int) * 432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 := rfl
  have hBridge19 : (q11EdgeS000G006082P08LogP4 * (q11EdgeS000G006082P08LogY ^ 2)) = q11EdgeS000G006082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 4 q11EdgeS000G006082P08LogP4 q11EdgeS000G006082P08LogP5 q11EdgeS000G006082P08LogP4_exact hBridge19
theorem q11EdgeS000G006082P08LogP6_exact : (q11EdgeS000G006082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P08LogP6 := by
  have hBridge1 : q11EdgeS000G006082P08LogP6 = N3.frac (5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361) (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041) := rfl
  have hBridge2 : q11EdgeS000G006082P08LogP5 = N3.frac (41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801) (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201) := rfl
  have hBridge3 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hInt4 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge8 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge10 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge9.trans hBridge8
  have hInt11 : (432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41231845604929719987501051810853722468256923006037917547778858646990954621996536762608713433236792248256584521423801 : Int) * (132753675784075485145561 : Int) * (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 : Int) = (5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361 : Int) * 432094121680230957333087051941624103032909440128480682215614274998681421259946295645707244604702968844779088329209216310201 * 3366012090646377437882841 := rfl
  have hBridge15 : (q11EdgeS000G006082P08LogP5 * (q11EdgeS000G006082P08LogY ^ 2)) = N3.frac (5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361) (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361 : Int) * 1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 = (5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361 : Int) * 1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 := rfl
  have hBridge19 : (q11EdgeS000G006082P08LogP5 * (q11EdgeS000G006082P08LogY ^ 2)) = q11EdgeS000G006082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08LogY ^ 2) 5 q11EdgeS000G006082P08LogP5 q11EdgeS000G006082P08LogP6 q11EdgeS000G006082P08LogP5_exact hBridge19
def q11EdgeS000G006082P08LogPositive : QI := ⟨((159765103859 : Rat) / 549755813888), ((159765105571 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082P08LogPositive_exact : logPos q11EdgeS000G006082P08LogArgument q11EdgeS000G006082P08LogK = q11EdgeS000G006082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P08LogArgument q11EdgeS000G006082P08LogK q11EdgeS000G006082P08LogDown q11EdgeS000G006082P08LogUp q11EdgeS000G006082P08LogY q11EdgeS000G006082P08LogH0 q11EdgeS000G006082P08LogP6 q11EdgeS000G006082P08LogPositive
    q11EdgeS000G006082P08LogDown_exact q11EdgeS000G006082P08LogUp_exact q11EdgeS000G006082P08LogY_exact q11EdgeS000G006082P08LogH0_exact q11EdgeS000G006082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P08LogDown = N3.frac (735157849445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P08LogUp = N3.frac (367578924723) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G006082P08LogY = N3.frac (-364353778331) (1834669477221) := rfl
  have hBridge7 : q11EdgeS000G006082P08LogH0 = N3.frac (8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852) (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685) := rfl
  have hBridge8 : q11EdgeS000G006082P08LogP6 = N3.frac (5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361) (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735157849445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735157849444 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834669477221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834669477220 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364353778331 : Int) * 1 < (0 : Int) * 1834669477221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364353778330 rfl
  have hBridge16 : q11EdgeS000G006082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082P08LogY) = N3.frac (364353778331) (1834669477221) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364353778331) (1834669477221))
  have hInt18 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364353778331 : Int) * (8028404430378691148362669748359093070957807167858504245744476990710463757925101585447169021897029919711883459931504234937852 : Int) * (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 : Int) = (-2925179488177815957056444007088988547763958926691760363927205519540850258257251707564674477315760524473978313546388614459933873169285012 : Int) * 1834669477221 * 7921725564137567551106595952263108555603339735688812507286261708309159389765682086837966151086221095487616619368835632353685 := rfl
  have hBridge22 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0) = N3.frac (-2925179488177815957056444007088988547763958926691760363927205519540850258257251707564674477315760524473978313546388614459933873169285012) (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2925179488177815957056444007088988547763958926691760363927205519540850258257251707564674477315760524473978313546388614459933873169285012 : Int) * (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 : Int) = (-5850358976355631914112888014177977095527917853383520727854411039081700516514503415129348954631521048947956627092777228919867746338570024 : Int) * 1 * 14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) = N3.frac (-5850358976355631914112888014177977095527917853383520727854411039081700516514503415129348954631521048947956627092777228919867746338570024) (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668405735916672951073756845870783538716282435717474718854316536867358399218299044610571539824714627264329908734151830809192124802415975791821818899202852147061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364353778331 : Int) * (5473679063415897791193855962469492652797078684237203450583415672040181500386391071878485871479246054260813876118528444746011359141454897361 : Int) * (2668405735916672951073756845870783538716282435717474718854316536867358399218299044610571539824714627264329908734151830809192124802415975791821818899202852147061 : Int) = (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491 : Int) * 1834669477221 * 1454434037872884407671349400105278647578991610706628424978234733529154648441538261501797243903686220404491557377535853902886236925103713071351161041 := rfl
  have hBridge32 : ((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) = N3.frac (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491) (2668405735916672951073756845870783538716282435717474718854316536867358399218299044610571539824714627264329908734151830809192124802415975791821818899202852147061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834669477221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364353778331 : Int) * (-364353778331 : Int) * (3366012090646377437882841 : Int) = (132753675784075485145561 : Int) * 1834669477221 * 1834669477221 := rfl
  have hBridge37 : (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) = N3.frac (132753675784075485145561) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082P08LogY ^ 2) = (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogY) := pow_two q11EdgeS000G006082P08LogY
  have hBridge39 : (q11EdgeS000G006082P08LogY ^ 2) = N3.frac (132753675784075485145561) (3366012090646377437882841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3366012090646377437882841 - (132753675784075485145561 : Int) * 1) * (3366012090646377437882841 : Int) = (3233258414862301952737280 : Int) * 1 * 3366012090646377437882841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2)) = N3.frac (3233258414862301952737280) (3366012090646377437882841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2668405735916672951073756845870783538716282435717474718854316536867358399218299044610571539824714627264329908734151830809192124802415975791821818899202852147061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3366012090646377437882841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2563165273200977747100076594648342930902084679007368970341683730722400550568219790591430317468327905225511169314367288552050837245514979469678334690961790074880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233258414862301952737280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491 : Int) * 3366012090646377437882841 * (2563165273200977747100076594648342930902084679007368970341683730722400550568219790591430317468327905225511169314367288552050837245514979469678334690961790074880 : Int) = (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491 : Int) * 2668405735916672951073756845870783538716282435717474718854316536867358399218299044610571539824714627264329908734151830809192124802415975791821818899202852147061 * (3233258414862301952737280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))) = N3.frac (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491) (2563165273200977747100076594648342930902084679007368970341683730722400550568219790591430317468327905225511169314367288552050837245514979469678334690961790074880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2563165273200977747100076594648342930902084679007368970341683730722400550568219790591430317468327905225511169314367288552050837245514979469678334690961790074880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491 : Int) * (1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 : Int) = (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491 : Int) * 1 * 2563165273200977747100076594648342930902084679007368970341683730722400550568219790591430317468327905225511169314367288552050837245514979469678334690961790074880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2)))) = N3.frac (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491) (1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G006082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G006082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G006082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367578924723 : Int) * 1099511627776 - (735157849445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G006082P08LogUp - q11EdgeS000G006082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735157849445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735157849445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735157849445 : Int) = (1 : Int) * 1099511627776 * (735157849445 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082P08LogUp - q11EdgeS000G006082P08LogDown) / q11EdgeS000G006082P08LogDown) = N3.frac (1) (735157849445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5850358976355631914112888014177977095527917853383520727854411039081700516514503415129348954631521048947956627092777228919867746338570024 : Int) * 1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 - (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491 : Int) * 14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385) * (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 : Int) = (-5674716739018027103030975799064350626656817666439231419671527367128193390796455414213508286144300633364582206481386963554697446299404896019514113386261986317817 : Int) * 14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 * 1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) = N3.frac (-5674716739018027103030975799064350626656817666439231419671527367128193390796455414213508286144300633364582206481386963554697446299404896019514113386261986317817) (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5674716739018027103030975799064350626656817666439231419671527367128193390796455414213508286144300633364582206481386963554697446299404896019514113386261986317817 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840) * (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 : Int) = (390707260545566662355359621704890455197985400605275497125410265536236013811359019716181340004598263182367359527292338341553696510253446006044543424997689294432754516946396503 : Int) * 14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) + ((q11EdgeS000G006082P08LogK : Rat) * L2.lo)) = N3.frac (390707260545566662355359621704890455197985400605275497125410265536236013811359019716181340004598263182367359527292338341553696510253446006044543424997689294432754516946396503) (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2819481800521075521810084254113177223992293146908105867375852103794640605625041769650573349215160695748062286245804017407255920970066477416646168160057969082368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5850358976355631914112888014177977095527917853383520727854411039081700516514503415129348954631521048947956627092777228919867746338570024 : Int) * 1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 + (1994355648126871715473998719198752181367259954040927169857218146395359684916790123452291328984864571921150977078939207638906404345033688145904150884491 : Int) * 14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385) * (2819481800521075521810084254113177223992293146908105867375852103794640605625041769650573349215160695748062286245804017407255920970066477416646168160057969082368 : Int) = (-1134943339028440568847959611727275760856853935271902486154225926053878834019708469208825114038778279139512324843213093563606975648692800085754594835274133371803 : Int) * 14533748099444502364715311595783432045553151723117849959081172021778955849467367331945495683348250758554687505136693012589812212722909385 * 1281582636600488873550038297324171465451042339503684485170841865361200275284109895295715158734163952612755584657183644276025418622757489734839167345480895037440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) = N3.frac (-1134943339028440568847959611727275760856853935271902486154225926053878834019708469208825114038778279139512324843213093563606975648692800085754594835274133371803) (2819481800521075521810084254113177223992293146908105867375852103794640605625041769650573349215160695748062286245804017407255920970066477416646168160057969082368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2819481800521075521810084254113177223992293146908105867375852103794640605625041769650573349215160695748062286245804017407255920970066477416646168160057969082368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735157849445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1134943339028440568847959611727275760856853935271902486154225926053878834019708469208825114038778279139512324843213093563606975648692800085754594835274133371803 : Int) * 735157849445 + (1 : Int) * 2819481800521075521810084254113177223992293146908105867375852103794640605625041769650573349215160695748062286245804017407255920970066477416646168160057969082368) * (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 : Int) = (-5674716695123026814203190173296695908108856608951858798091034742519325360766966287640954167940602533997110324236760638358969453808674124803886817606193190365703 : Int) * 2819481800521075521810084254113177223992293146908105867375852103794640605625041769650573349215160695748062286245804017407255920970066477416646168160057969082368 * 735157849445 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) + ((q11EdgeS000G006082P08LogUp - q11EdgeS000G006082P08LogDown) / q11EdgeS000G006082P08LogDown)) = N3.frac (-5674716695123026814203190173296695908108856608951858798091034742519325360766966287640954167940602533997110324236760638358969453808674124803886817606193190365703) (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5674716695123026814203190173296695908108856608951858798091034742519325360766966287640954167940602533997110324236760638358969453808674124803886817606193190365703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840) * (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 : Int) = (390707264731720101766702531972745154919990432072516642040080646161332197527786668936793610477298697696959029467354110561637725128299232987881203370001115687865107616845716137 : Int) * 14097409002605377609050421270565886119961465734540529336879260518973203028125208848252866746075803478740311431229020087036279604850332387083230840800289845411840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) + ((q11EdgeS000G006082P08LogUp - q11EdgeS000G006082P08LogDown) / q11EdgeS000G006082P08LogDown)) + ((q11EdgeS000G006082P08LogK : Rat) * L2.hi)) = N3.frac (390707264731720101766702531972745154919990432072516642040080646161332197527786668936793610477298697696959029467354110561637725128299232987881203370001115687865107616845716137) (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319530207718 : Int) * 1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 ≤ (390707260545566662355359621704890455197985400605275497125410265536236013811359019716181340004598263182367359527292338341553696510253446006044543424997689294432754516946396503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194688222839266053871216253872548821153811931004899869112109734645079383302587455433079013688291238522066473611271242071441139923068740218177481381899141499148995951044067328 rfl
  have hInt115 : (390707260545566662355359621704890455197985400605275497125410265536236013811359019716181340004598263182367359527292338341553696510253446006044543424997689294432754516946396503 : Int) * 1099511627776 < ((319530207718 : Int)+1) * 1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149745466526633757782914802967001780801741670693072365316225504667398017298342648655977644682280229711071747292985586907696243046819220891292012560389242500851004048955932671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) + ((q11EdgeS000G006082P08LogK : Rat) * L2.lo))) = N3.frac (319530207718) 1099511627776 := root129_rdn_cert (319530207718 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319530211142 : Int)-1) * 1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 < (390707264731720101766702531972745154919990432072516642040080646161332197527786668936793610477298697696959029467354110561637725128299232987881203370001115687865107616845716137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 922551810630845268506633750884285162302246183897076244513582922649846912607376397390173134783334916257383846036073271811470246494753984785795708668968262111449468445300621311 rfl
  have hInt119 : (390707264731720101766702531972745154919990432072516642040080646161332197527786668936793610477298697696959029467354110561637725128299232987881203370001115687865107616845716137 : Int) * 1099511627776 ≤ (319530211142 : Int) * 1344433689365899811654131056839550601955553601697972234428335239312477400600930104089056658370571468233138220904256828979137382969887961109469493942288384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421881878735054543147497305955265439653307417800895989914752316662630487993553706698883523587236551975754374868183557167667136475133976323673785273320121888550531554699378688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) + ((q11EdgeS000G006082P08LogUp - q11EdgeS000G006082P08LogDown) / q11EdgeS000G006082P08LogDown)) + ((q11EdgeS000G006082P08LogK : Rat) * L2.hi))) = N3.frac (319530211142) 1099511627776 := root129_rup_cert (319530211142 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082P08LogPositive.lo = N3.frac (159765103859) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G006082P08LogPositive.hi = N3.frac (159765105571) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319530207718 : Int) * 549755813888 = (159765103859 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) + ((q11EdgeS000G006082P08LogK : Rat) * L2.lo))) = q11EdgeS000G006082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319530211142 : Int) * 549755813888 = (159765105571 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082P08LogY * q11EdgeS000G006082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P08LogY) * q11EdgeS000G006082P08LogP6) / ((1 : Rat) - (q11EdgeS000G006082P08LogY ^ 2))))) + ((q11EdgeS000G006082P08LogUp - q11EdgeS000G006082P08LogDown) / q11EdgeS000G006082P08LogDown)) + ((q11EdgeS000G006082P08LogK : Rat) * L2.hi))) = q11EdgeS000G006082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082P08LogValue : QI := ⟨((159765103859 : Rat) / 549755813888), ((159765105571 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082P08LogValue_exact : logI q11EdgeS000G006082P08LogArgument = q11EdgeS000G006082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P08LogArgument q11EdgeS000G006082P08LogK q11EdgeS000G006082P08LogPositive q11EdgeS000G006082P08LogValue q11EdgeS000G006082P08LogK_exact q11EdgeS000G006082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P08LogArgument = N3.frac (33432770332996806626195792685996583862566481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (33432770332996806626195792685996583862566481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33432770332996806626195792685996583862566480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P08LogPositive.lo = N3.frac (159765103859) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082P08LogPositive.hi = N3.frac (159765105571) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G006082P08LogValue.lo = N3.frac (159765103859) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082P08LogValue.hi = N3.frac (159765105571) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159765103859 : Int) * 549755813888 = (159765103859 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082P08LogPositive.lo = q11EdgeS000G006082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159765105571 : Int) * 549755813888 = (159765105571 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G006082P08LogPositive.hi = q11EdgeS000G006082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P08AtanMagnitude : Rat := ((5781825990138983053559 : Rat) / 57083734550000000000)
def q11EdgeS000G006082P08AtanReduced : Rat := ((57083734550000000000 : Rat) / 5781825990138983053559)
def q11EdgeS000G006082P08AtanRatio : Rat := ((57083734550000000000 : Rat) / 5781825990138983053559)
def q11EdgeS000G006082P08AtanDown : Rat := ((5427716953 : Rat) / 549755813888)
def q11EdgeS000G006082P08AtanUp : Rat := ((10855433907 : Rat) / 1099511627776)
def q11EdgeS000G006082P08AtanIndex : Nat := 0
theorem q11EdgeS000G006082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P08AtanArgument = q11EdgeS000G006082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P08AtanArgument = N3.frac (5781825990138983053559) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (5781825990138983053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781825990138983053559 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P08AtanMagnitude = N3.frac (5781825990138983053559) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781825990138983053559 : Int) * 57083734550000000000 = (5781825990138983053559 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082P08AtanArgument = q11EdgeS000G006082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P08AtanMagnitude = q11EdgeS000G006082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P08AtanMagnitude = N3.frac (5781825990138983053559) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (5781825990138983053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5724742255588983053558 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (5781825990138983053559 : Int) = (57083734550000000000 : Int) * 1 * (5781825990138983053559 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P08AtanMagnitude) = N3.frac (57083734550000000000) (5781825990138983053559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P08AtanReduced = N3.frac (57083734550000000000) (5781825990138983053559) := rfl
  have hInt14 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 5781825990138983053559 = (57083734550000000000 : Int) * 5781825990138983053559 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P08AtanMagnitude) = q11EdgeS000G006082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P08AtanIndex_exact : atIdx q11EdgeS000G006082P08AtanReduced = q11EdgeS000G006082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P08AtanReduced = N3.frac (57083734550000000000) (5781825990138983053559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5781825990138983053559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5781825990138983053558 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 5781825990138983053559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5325156113738983053558 rfl
  have hBridge13 : q11EdgeS000G006082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P08AtanIndex]
theorem q11EdgeS000G006082P08AtanRatio_exact : (q11EdgeS000G006082P08AtanReduced - (q11EdgeS000G006082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P08AtanReduced * ((q11EdgeS000G006082P08AtanIndex : Rat) / 4)) = q11EdgeS000G006082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P08AtanReduced = N3.frac (57083734550000000000) (5781825990138983053559) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 5781825990138983053559) * (5781825990138983053559 : Int) = (57083734550000000000 : Int) * 5781825990138983053559 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P08AtanReduced - ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (5781825990138983053559) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5781825990138983053559 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P08AtanReduced * ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P08AtanReduced * ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (5781825990138983053559 : Int) = (57083734550000000000 : Int) * 5781825990138983053559 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P08AtanReduced - ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P08AtanReduced * ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (5781825990138983053559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P08AtanRatio = N3.frac (57083734550000000000) (5781825990138983053559) := rfl
  have hInt35 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5781825990138983053559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 5781825990138983053559 = (57083734550000000000 : Int) * 5781825990138983053559 := rfl
  have hBridge38 : ((q11EdgeS000G006082P08AtanReduced - ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P08AtanReduced * ((q11EdgeS000G006082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P08AtanDown_exact : rdn q11EdgeS000G006082P08AtanRatio = q11EdgeS000G006082P08AtanDown := by
  have hBridge1 : q11EdgeS000G006082P08AtanRatio = N3.frac (57083734550000000000) (5781825990138983053559) := rfl
  have hInt2 : 0 < (5781825990138983053559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10855433906 : Int) * 5781825990138983053559 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2656852568836217428546 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((10855433906 : Int)+1) * 5781825990138983053559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3124973421302765625012 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P08AtanRatio) = N3.frac (10855433906) 1099511627776 := root129_rdn_cert (10855433906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10855433906 : Int) * 549755813888 = (5427716953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P08AtanRatio) = q11EdgeS000G006082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P08AtanUp_exact : rup q11EdgeS000G006082P08AtanRatio = q11EdgeS000G006082P08AtanUp := by
  have hBridge1 : q11EdgeS000G006082P08AtanRatio = N3.frac (57083734550000000000) (5781825990138983053559) := rfl
  have hInt2 : 0 < (5781825990138983053559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10855433907 : Int)-1) * 5781825990138983053559 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2656852568836217428545 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (10855433907 : Int) * 5781825990138983053559 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3124973421302765625013 rfl
  have hBridge5 : (rup q11EdgeS000G006082P08AtanRatio) = N3.frac (10855433907) 1099511627776 := root129_rup_cert (10855433907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P08AtanUp = N3.frac (10855433907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10855433907 : Int) * 1099511627776 = (10855433907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P08AtanRatio) = q11EdgeS000G006082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P08AtanH0 : Rat := ((8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G006082P08AtanH1 : Rat := ((9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G006082P08AtanH2 : Rat := ((19130308929254385178069722425019645627472346833078165845524078198493639637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G006082P08AtanH3 : Rat := ((9042355845194950212254665771182734709332372122975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G006082P08AtanH4 : Rat := ((3324280862938333278004103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G006082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P08AtanP1 : Rat := ((29460111321883604209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G006082P08AtanP2 : Rat := ((867898159097774521763469056576162515681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G006082P08AtanP3 : Rat := ((25568376383078284800871480847835758187781624452524760101329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G006082P08AtanP4 : Rat := ((753247214565305935880800312417911665481694442885025167833079778747858570893761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G006082P08AtanP5 : Rat := ((22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G006082P08AtanP6 : Rat := ((653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G006082P08AtanH6_exact : hsum (-q11EdgeS000G006082P08AtanDown ^ 2) 6 0 = q11EdgeS000G006082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge8 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (-29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P08AtanH5_exact : hsum (-q11EdgeS000G006082P08AtanDown ^ 2) 5 1 = q11EdgeS000G006082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge8 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (-29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-29460111321883604209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH6)) = q11EdgeS000G006082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P08AtanDown ^ 2) 5 0 q11EdgeS000G006082P08AtanH6 q11EdgeS000G006082P08AtanH5 q11EdgeS000G006082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f4ccf6ea8ee6ccae : q11EdgeS000G006082P08AtanH4 = N3.frac (3324280862938333278004103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanH4_exact : hsum (-q11EdgeS000G006082P08AtanDown ^ 2) 4 2 = q11EdgeS000G006082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge8 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (-29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P08AtanH4 = N3.frac (3324280862938333278004103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4ccf6ea8ee6ccae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-29460111321883604209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-29460111321883604209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH5) = N3.frac (-29460111321883604209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-29460111321883604209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324280862938333278004103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH5)) = N3.frac (3324280862938333278004103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324280862938333278004103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324280862938333278004103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH5)) = q11EdgeS000G006082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P08AtanDown ^ 2) 4 1 q11EdgeS000G006082P08AtanH5 q11EdgeS000G006082P08AtanH4 q11EdgeS000G006082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb06d0852968eb76 : q11EdgeS000G006082P08AtanH3 = N3.frac (9042355845194950212254665771182734709332372122975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanH3_exact : hsum (-q11EdgeS000G006082P08AtanDown ^ 2) 3 3 = q11EdgeS000G006082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge8 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (-29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P08AtanH3 = N3.frac (9042355845194950212254665771182734709332372122975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eb06d0852968eb76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P08AtanH4 = N3.frac (3324280862938333278004103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4ccf6ea8ee6ccae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-29460111321883604209 : Int) * (3324280862938333278004103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-97933684287370590090590178466639255530069527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH4) = N3.frac (-97933684287370590090590178466639255530069527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-97933684287370590090590178466639255530069527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042355845194950212254665771182734709332372122975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH4)) = N3.frac (9042355845194950212254665771182734709332372122975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042355845194950212254665771182734709332372122975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042355845194950212254665771182734709332372122975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH4)) = q11EdgeS000G006082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P08AtanDown ^ 2) 3 2 q11EdgeS000G006082P08AtanH4 q11EdgeS000G006082P08AtanH3 q11EdgeS000G006082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d25cf4c46fa8fc2 : q11EdgeS000G006082P08AtanH2 = N3.frac (19130308929254385178069722425019645627472346833078165845524078198493639637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanH2_exact : hsum (-q11EdgeS000G006082P08AtanDown ^ 2) 2 4 = q11EdgeS000G006082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge8 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (-29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P08AtanH2 = N3.frac (19130308929254385178069722425019645627472346833078165845524078198493639637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d25cf4c46fa8fc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P08AtanH3 = N3.frac (9042355845194950212254665771182734709332372122975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eb06d0852968eb76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-29460111321883604209 : Int) * (9042355845194950212254665771182734709332372122975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-266388809811528139884165042453785344425447555629137077287789975601775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH3) = N3.frac (-266388809811528139884165042453785344425447555629137077287789975601775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-266388809811528139884165042453785344425447555629137077287789975601775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130308929254385178069722425019645627472346833078165845524078198493639637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH3)) = N3.frac (19130308929254385178069722425019645627472346833078165845524078198493639637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130308929254385178069722425019645627472346833078165845524078198493639637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130308929254385178069722425019645627472346833078165845524078198493639637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH3)) = q11EdgeS000G006082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P08AtanDown ^ 2) 2 3 q11EdgeS000G006082P08AtanH3 q11EdgeS000G006082P08AtanH2 q11EdgeS000G006082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74a9d3c0a8f7251a : q11EdgeS000G006082P08AtanH1 = N3.frac (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanH1_exact : hsum (-q11EdgeS000G006082P08AtanDown ^ 2) 1 5 = q11EdgeS000G006082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge8 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (-29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P08AtanH1 = N3.frac (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_74a9d3c0a8f7251a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P08AtanH2 = N3.frac (19130308929254385178069722425019645627472346833078165845524078198493639637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d25cf4c46fa8fc2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-29460111321883604209 : Int) * (19130308929254385178069722425019645627472346833078165845524078198493639637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-563581030677858122362705888515698457027515279335727582596455121080636877523512147919982432133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH2) = N3.frac (-563581030677858122362705888515698457027515279335727582596455121080636877523512147919982432133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-563581030677858122362705888515698457027515279335727582596455121080636877523512147919982432133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH2)) = N3.frac (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH2)) = q11EdgeS000G006082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P08AtanDown ^ 2) 1 4 q11EdgeS000G006082P08AtanH2 q11EdgeS000G006082P08AtanH1 q11EdgeS000G006082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c1065029aa5ad6a : q11EdgeS000G006082P08AtanH0 = N3.frac (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanH0_exact : hsum (-q11EdgeS000G006082P08AtanDown ^ 2) 0 6 = q11EdgeS000G006082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge8 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (-29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P08AtanH0 = N3.frac (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c1065029aa5ad6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P08AtanH1 = N3.frac (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_74a9d3c0a8f7251a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-29460111321883604209 : Int) * (9636409178690615677683301632493643256098143278946968761826907673920574766546850844400990995738747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-283889687147446490592515182597686113841000167446018439697292838092631075284904432033456034098990042980660644913586123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH1) = N3.frac (-283889687147446490592515182597686113841000167446018439697292838092631075284904432033456034098990042980660644913586123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-283889687147446490592515182597686113841000167446018439697292838092631075284904432033456034098990042980660644913586123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH1)) = N3.frac (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P08AtanDown ^ 2)) * q11EdgeS000G006082P08AtanH1)) = q11EdgeS000G006082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P08AtanDown ^ 2) 0 5 q11EdgeS000G006082P08AtanH1 q11EdgeS000G006082P08AtanH0 q11EdgeS000G006082P08AtanH1_exact hBridge33
theorem q11EdgeS000G006082P08AtanP0_exact : (q11EdgeS000G006082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9aaa3b1efdc45759 : q11EdgeS000G006082P08AtanP1 = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanP1_exact : (q11EdgeS000G006082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P08AtanP1 = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9aaa3b1efdc45759
  have hBridge2 : q11EdgeS000G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge10 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (29460111321883604209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08AtanP0 * (q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29460111321883604209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (29460111321883604209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P08AtanP0 * (q11EdgeS000G006082P08AtanDown ^ 2)) = q11EdgeS000G006082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08AtanDown ^ 2) 0 q11EdgeS000G006082P08AtanP0 q11EdgeS000G006082P08AtanP1 q11EdgeS000G006082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c6d830e3a7e4f2d : q11EdgeS000G006082P08AtanP2 = N3.frac (867898159097774521763469056576162515681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanP2_exact : (q11EdgeS000G006082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P08AtanP2 = N3.frac (867898159097774521763469056576162515681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c6d830e3a7e4f2d
  have hBridge2 : q11EdgeS000G006082P08AtanP1 = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9aaa3b1efdc45759
  have hBridge3 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge10 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29460111321883604209 : Int) * (29460111321883604209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (867898159097774521763469056576162515681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08AtanP1 * (q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (867898159097774521763469056576162515681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (867898159097774521763469056576162515681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (867898159097774521763469056576162515681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P08AtanP1 * (q11EdgeS000G006082P08AtanDown ^ 2)) = q11EdgeS000G006082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08AtanDown ^ 2) 1 q11EdgeS000G006082P08AtanP1 q11EdgeS000G006082P08AtanP2 q11EdgeS000G006082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_42f311e3bda80ba4 : q11EdgeS000G006082P08AtanP3 = N3.frac (25568376383078284800871480847835758187781624452524760101329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanP3_exact : (q11EdgeS000G006082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P08AtanP3 = N3.frac (25568376383078284800871480847835758187781624452524760101329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42f311e3bda80ba4
  have hBridge2 : q11EdgeS000G006082P08AtanP2 = N3.frac (867898159097774521763469056576162515681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c6d830e3a7e4f2d
  have hBridge3 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge10 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (867898159097774521763469056576162515681 : Int) * (29460111321883604209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (25568376383078284800871480847835758187781624452524760101329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08AtanP2 * (q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (25568376383078284800871480847835758187781624452524760101329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25568376383078284800871480847835758187781624452524760101329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (25568376383078284800871480847835758187781624452524760101329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P08AtanP2 * (q11EdgeS000G006082P08AtanDown ^ 2)) = q11EdgeS000G006082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08AtanDown ^ 2) 2 q11EdgeS000G006082P08AtanP2 q11EdgeS000G006082P08AtanP3 q11EdgeS000G006082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07c220da1b5e8a3b : q11EdgeS000G006082P08AtanP4 = N3.frac (753247214565305935880800312417911665481694442885025167833079778747858570893761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanP4_exact : (q11EdgeS000G006082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P08AtanP4 = N3.frac (753247214565305935880800312417911665481694442885025167833079778747858570893761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07c220da1b5e8a3b
  have hBridge2 : q11EdgeS000G006082P08AtanP3 = N3.frac (25568376383078284800871480847835758187781624452524760101329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42f311e3bda80ba4
  have hBridge3 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge10 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25568376383078284800871480847835758187781624452524760101329 : Int) * (29460111321883604209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (753247214565305935880800312417911665481694442885025167833079778747858570893761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08AtanP3 * (q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (753247214565305935880800312417911665481694442885025167833079778747858570893761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (753247214565305935880800312417911665481694442885025167833079778747858570893761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (753247214565305935880800312417911665481694442885025167833079778747858570893761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P08AtanP3 * (q11EdgeS000G006082P08AtanDown ^ 2)) = q11EdgeS000G006082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08AtanDown ^ 2) 3 q11EdgeS000G006082P08AtanP3 q11EdgeS000G006082P08AtanP4 q11EdgeS000G006082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da8ec96c34503c20 : q11EdgeS000G006082P08AtanP5 = N3.frac (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanP5_exact : (q11EdgeS000G006082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P08AtanP5 = N3.frac (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da8ec96c34503c20
  have hBridge2 : q11EdgeS000G006082P08AtanP4 = N3.frac (753247214565305935880800312417911665481694442885025167833079778747858570893761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07c220da1b5e8a3b
  have hBridge3 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge10 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (753247214565305935880800312417911665481694442885025167833079778747858570893761 : Int) * (29460111321883604209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08AtanP4 * (q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P08AtanP4 * (q11EdgeS000G006082P08AtanDown ^ 2)) = q11EdgeS000G006082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08AtanDown ^ 2) 4 q11EdgeS000G006082P08AtanP4 q11EdgeS000G006082P08AtanP5 q11EdgeS000G006082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0f12e9806d64c18 : q11EdgeS000G006082P08AtanP6 = N3.frac (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanP6_exact : (q11EdgeS000G006082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P08AtanP6 = N3.frac (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0f12e9806d64c18
  have hBridge2 : q11EdgeS000G006082P08AtanP5 = N3.frac (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da8ec96c34503c20
  have hBridge3 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5427716953 : Int) * (5427716953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (29460111321883604209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P08AtanDown ^ 2) = (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanDown) := pow_two q11EdgeS000G006082P08AtanDown
  have hBridge10 : (q11EdgeS000G006082P08AtanDown ^ 2) = N3.frac (29460111321883604209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22190746793992657904677895820720215617776213089709743070434356969554204190828566107346733111440049 : Int) * (29460111321883604209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P08AtanP5 * (q11EdgeS000G006082P08AtanDown ^ 2)) = N3.frac (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P08AtanP5 * (q11EdgeS000G006082P08AtanDown ^ 2)) = q11EdgeS000G006082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P08AtanDown ^ 2) 5 q11EdgeS000G006082P08AtanP5 q11EdgeS000G006082P08AtanP6 q11EdgeS000G006082P08AtanP5_exact hBridge19
def q11EdgeS000G006082P08AtanSeries : QI := ⟨((186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Rat) / (45045 * 2 ^ 507)), ((186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G006082P08AtanShifted : QI := ⟨((186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Rat) / (45045 * 2 ^ 507)), ((186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G006082P08AtanPositive : QI := ⟨((561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G006082P08AtanValue : QI := ⟨((1716253744963 : Rat) / 1099511627776), ((1716253744965 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3b4b2c5632357f25 : q11EdgeS000G006082P08AtanSeries.lo = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b3c10aa74575a97 : q11EdgeS000G006082P08AtanSeries.hi = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanSeries_exact : atser q11EdgeS000G006082P08AtanRatio = q11EdgeS000G006082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P08AtanRatio q11EdgeS000G006082P08AtanDown q11EdgeS000G006082P08AtanUp q11EdgeS000G006082P08AtanH0 q11EdgeS000G006082P08AtanP6 q11EdgeS000G006082P08AtanSeries
    q11EdgeS000G006082P08AtanDown_exact q11EdgeS000G006082P08AtanUp_exact q11EdgeS000G006082P08AtanH0_exact q11EdgeS000G006082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P08AtanDown = N3.frac (5427716953) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082P08AtanUp = N3.frac (10855433907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082P08AtanH0 = N3.frac (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0c1065029aa5ad6a
  have hBridge7 : q11EdgeS000G006082P08AtanP6 = N3.frac (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0f12e9806d64c18
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5427716953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5427716953 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5427716953 : Int) * (8737505004425292263624407417425250111300641980450971434644516252487438628971936520755194228649179902462297162485525930037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (47424704039441498841253941364137977639371631357077232241138772392110099066018056814942804077646912046141496752146484707582916817261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanH0) = N3.frac (47424704039441498841253941364137977639371631357077232241138772392110099066018056814942804077646912046141496752146484707582916817261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5427716953 : Int) * (653741870866755393196506585966128720031261916019920987539452923711463444481880864425903953618586861357362822347566241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3548325835389425051756859657024508737493870991564587429788390390374125818054079069170773501405329603292418782227812544566183673 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanP6) = N3.frac (3548325835389425051756859657024508737493870991564587429788390390374125818054079069170773501405329603292418782227812544566183673) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3548325835389425051756859657024508737493870991564587429788390390374125818054079069170773501405329603292418782227812544566183673 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3548325835389425051756859657024508737493870991564587429788390390374125818054079069170773501405329603292418782227812544566183673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanP6) / (13 : Rat)) = N3.frac (3548325835389425051756859657024508737493870991564587429788390390374125818054079069170773501405329603292418782227812544566183673) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((47424704039441498841253941364137977639371631357077232241138772392110099066018056814942804077646912046141496752146484707582916817261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3548325835389425051756859657024508737493870991564587429788390390374125818054079069170773501405329603292418782227812544566183673 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanH0) - ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanP6) / (13 : Rat))) = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((47424704039441498841253941364137977639371631357077232241138772392110099066018056814942804077646912046141496752146484707582916817261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3548325835389425051756859657024508737493870991564587429788390390374125818054079069170773501405329603292418782227812544566183673 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (186332084902804844229515430334564233345540352184267511010236220331644588550884647155121471337672550861262602454845099067217804643433121620576428447796764737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanH0) + ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanP6) / (13 : Rat))) = N3.frac (186332084902804844229515430334564233345540352184267511010236220331644588550884647155121471337672550861262602454845099067217804643433121620576428447796764737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10855433907 : Int) * 549755813888 - (5427716953 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G006082P08AtanUp - q11EdgeS000G006082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((186332084902804844229515430334564233345540352184267511010236220331644588550884647155121471337672550861262602454845099067217804643433121620576428447796764737 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanH0) + ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P08AtanUp - q11EdgeS000G006082P08AtanDown)) = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P08AtanSeries.lo = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b4b2c5632357f25
  have hBridge52 : q11EdgeS000G006082P08AtanSeries.hi = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b3c10aa74575a97
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanH0) - ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanP6) / (13 : Rat))) = q11EdgeS000G006082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanH0) + ((q11EdgeS000G006082P08AtanDown * q11EdgeS000G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P08AtanUp - q11EdgeS000G006082P08AtanDown)) = q11EdgeS000G006082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_730281b32224f3fa : q11EdgeS000G006082P08AtanShifted.lo = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b16b6535e7a15661 : q11EdgeS000G006082P08AtanShifted.hi = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanShifted_exact : atanS q11EdgeS000G006082P08AtanReduced = q11EdgeS000G006082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P08AtanReduced q11EdgeS000G006082P08AtanRatio q11EdgeS000G006082P08AtanIndex q11EdgeS000G006082P08AtanSeries q11EdgeS000G006082P08AtanShifted
    q11EdgeS000G006082P08AtanIndex_exact q11EdgeS000G006082P08AtanRatio_exact q11EdgeS000G006082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P08AtanSeries.lo = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b4b2c5632357f25
  have hBridge5 : q11EdgeS000G006082P08AtanSeries.hi = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b3c10aa74575a97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P08AtanSeries.lo) = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P08AtanSeries.hi) = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P08AtanShifted.lo = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_730281b32224f3fa
  have hBridge17 : q11EdgeS000G006082P08AtanShifted.hi = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b16b6535e7a15661
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P08AtanSeries.lo) = q11EdgeS000G006082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P08AtanSeries.hi) = q11EdgeS000G006082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7c394fda3b9c0ede : q11EdgeS000G006082P08AtanPositive.lo = N3.frac (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b5374b7c40388f5 : q11EdgeS000G006082P08AtanPositive.hi = N3.frac (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P08AtanPositive_exact : atanP q11EdgeS000G006082P08AtanMagnitude = q11EdgeS000G006082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P08AtanMagnitude q11EdgeS000G006082P08AtanReduced q11EdgeS000G006082P08AtanShifted q11EdgeS000G006082P08AtanPositive
    q11EdgeS000G006082P08AtanReduced_exact q11EdgeS000G006082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P08AtanMagnitude = N3.frac (5781825990138983053559) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (5781825990138983053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5724742255588983053558 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P08AtanShifted.lo = N3.frac (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_730281b32224f3fa
  have hBridge24 : q11EdgeS000G006082P08AtanShifted.hi = N3.frac (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b16b6535e7a15661
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (186332084919970269455221469160563262546716277018550421573754729302646874347555163509508231879459561165522245501829279256715334102457224899931108722652946497 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P08AtanShifted.hi) = N3.frac (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (186332084902804844229515405744666194096824743509230087830390669499118617008293758721576066044980631746494653101384734328283653826970960781835494604143910847 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P08AtanShifted.lo) = N3.frac (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P08AtanPositive.lo = N3.frac (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c394fda3b9c0ede
  have hBridge46 : q11EdgeS000G006082P08AtanPositive.hi = N3.frac (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b5374b7c40388f5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P08AtanShifted.hi) = q11EdgeS000G006082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P08AtanShifted.lo) = q11EdgeS000G006082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P08AtanValue_exact : atanI q11EdgeS000G006082P08AtanArgument = q11EdgeS000G006082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P08AtanArgument q11EdgeS000G006082P08AtanMagnitude q11EdgeS000G006082P08AtanPositive q11EdgeS000G006082P08AtanValue
    q11EdgeS000G006082P08AtanMagnitude_exact q11EdgeS000G006082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P08AtanArgument = N3.frac (5781825990138983053559) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (5781825990138983053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781825990138983053559 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P08AtanPositive.lo = N3.frac (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c394fda3b9c0ede
  have hBridge10 : q11EdgeS000G006082P08AtanPositive.hi = N3.frac (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b5374b7c40388f5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716253744963 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191409789863242302731246729217542445734703715037155503254912278161461842943821095807248986175610364287102406924075861764010904025481506014347020240907345742201263275114496 rfl
  have hInt13 : (561909205007733646410182540407317099806269793030058204126789219834104596767594584499921939490821766829250795207508519775168954118461606163428530109595760002263273186819971 : Int) * 1099511627776 < ((1716253744963 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168575268566156404628968431655502485445957029503884178000641578469129824192527940630048136160376825065587267603575367236502258379570758463404892662567854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P08AtanPositive.lo) = N3.frac (1716253744963) 1099511627776 := root129_rdn_cert (1716253744963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716253744965 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191409791842281606262518470795469024941001223821921033257960570749848593267369107066386889683657183199192925999222983312890672900159598611652030463559487210190240871350271 rfl
  have hInt17 : (561909205008061050915341422292327120313932142285452640470607640053916886263869862877083003406537366103444490452070469899797081451432470800673825377921929139631585973993597 : Int) * 1099511627776 ≤ (1716253744965 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168575266587117101097696690077575906239659520719118647997593285880743073868979929370910232652330006153496748528428245687622489504892665866099882439915712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G006082P08AtanPositive.hi) = N3.frac (1716253744965) 1099511627776 := root129_rup_cert (1716253744965 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P08AtanValue.lo = N3.frac (1716253744963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082P08AtanValue.hi = N3.frac (1716253744965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716253744963 : Int) * 1099511627776 = (1716253744963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P08AtanPositive.lo) = q11EdgeS000G006082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716253744965 : Int) * 1099511627776 = (1716253744965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P08AtanPositive.hi) = q11EdgeS000G006082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P08 : EV := ⟨⟨((-533534809285 : Rat) / 549755813888), ((-1067069616589 : Rat) / 1099511627776)⟩, ⟨((159765103859 : Rat) / 1099511627776), ((159765105571 : Rat) / 1099511627776)⟩, ⟨((1716253744963 : Rat) / 1099511627776), ((1716253744965 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082P08AtU_exact : edge q11EdgeS000G006082P08U q11EdgeS000G006082Y = q11EdgeS000G006082P08 := by
  refine q11Edge082_exact q11EdgeS000G006082P08U q11EdgeS000G006082Y q11EdgeS000G006082P08LogArgument q11EdgeS000G006082P08AtanArgument q11EdgeS000G006082P08LogValue q11EdgeS000G006082P08AtanValue q11EdgeS000G006082P08
    q11EdgeS000G006082P08LogArgument_exact q11EdgeS000G006082P08AtanArgument_exact q11EdgeS000G006082P08LogValue_exact q11EdgeS000G006082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P08U = N3.frac (5781825990138983053559) (5000124275004297205000) := rfl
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
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (5781825990138983053559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781825990138983053559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P08LogValue.lo = N3.frac (159765103859) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082P08LogValue.hi = N3.frac (159765105571) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159765103859 : Int) * (1099511627776 : Int) = (159765103859 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.lo) = N3.frac (159765103859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159765105571 : Int) * (1099511627776 : Int) = (159765105571 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.hi) = N3.frac (159765105571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P08AtanValue.lo = N3.frac (1716253744963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082P08AtanValue.hi = N3.frac (1716253744965) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159765103859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939746523917 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939746523917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5781825990138983053559 : Int) * (-939746523917 : Int) * (5497694780692266689264437166080000 : Int) = (-5433450876126076044295440485470603 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5433450876126076044295440485470603) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1716253744963 : Int) * (8590148094831666701975683072 : Int) = (153078395621736393080703125 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.lo) = N3.frac (153078395621736393080703125) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5433450876126076044295440485470603 : Int) * 8590148094831666701975683072 + (153078395621736393080703125 : Int) * 5497694780692266689264437166080000) * (5497694780692266689264437166080000 : Int) = (-5335480702928164752723790485470603 : Int) * 5497694780692266689264437166080000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.lo)) = N3.frac (-5335480702928164752723790485470603) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159765105571 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939746522205 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.hi) - (1 : Rat)) = N3.frac (-939746522205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5781825990138983053559 : Int) * (-939746522205 : Int) * (1099538956138453337852887433216000 : Int) = (-1086690173245517989835500299555519 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1086690173245517989835500299555519) (1099538956138453337852887433216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1716253744965 : Int) * (8590148094831666701975683072 : Int) = (153078395621914779751171875 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.hi) = N3.frac (153078395621914779751171875) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1086690173245517989835500299555519 : Int) * 8590148094831666701975683072 + (153078395621914779751171875 : Int) * 1099538956138453337852887433216000) * (1099538956138453337852887433216000 : Int) = (-1067096138605912898027350299555519 : Int) * 1099538956138453337852887433216000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.hi)) = N3.frac (-1067096138605912898027350299555519) (1099538956138453337852887433216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497694780692266689264437166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1067069618570 : Int) * 5497694780692266689264437166080000 ≤ (-5335480702928164752723790485470603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593699798476274274153360179331072 rfl
  have hInt80 : (-5335480702928164752723790485470603 : Int) * 1099511627776 < ((-1067069618570 : Int)+1) * 5497694780692266689264437166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903994982215992415111076986748927 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.lo))) = N3.frac (-1067069618570) 1099511627776 := root129_rdn_cert (-1067069618570 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1099538956138453337852887433216000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1067069616589 : Int)-1) * 1099538956138453337852887433216000 < (-1067096138605912898027350299555519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356824289760899953776445678944255 rfl
  have hInt84 : (-1067096138605912898027350299555519 : Int) * 1099511627776 ≤ (-1067069616589 : Int) * 1099538956138453337852887433216000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742714666377553384076441754271744 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.hi))) = N3.frac (-1067069616589) 1099511627776 := root129_rup_cert (-1067069616589 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P08.g.lo = N3.frac (-533534809285) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1067069618570 : Int) * 549755813888 = (-533534809285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.lo))) = q11EdgeS000G006082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P08.g.hi = N3.frac (-1067069616589) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1067069616589 : Int) * 1099511627776 = (-1067069616589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P08AtanValue.hi))) = q11EdgeS000G006082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P08.l.lo = N3.frac (159765103859) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159765103859 : Int) * 1099511627776 = (159765103859 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.lo) = q11EdgeS000G006082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P08.l.hi = N3.frac (159765105571) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159765105571 : Int) * 1099511627776 = (159765105571 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P08LogValue.hi) = q11EdgeS000G006082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P08.a.lo = N3.frac (1716253744963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716253744963 : Int) * 1099511627776 = (1716253744963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082P08AtanValue.lo = q11EdgeS000G006082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P08.a.hi = N3.frac (1716253744965) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716253744965 : Int) * 1099511627776 = (1716253744965 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082P08AtanValue.hi = q11EdgeS000G006082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P08_exact : edge (q11EdgeS000G006082X - pinnedEdge 8) q11EdgeS000G006082Y = q11EdgeS000G006082P08 := by
  rw [q11EdgeS000G006082P08U_exact]
  exact q11EdgeS000G006082P08AtU_exact

end Li2Lean.P0.Q11Data
end
