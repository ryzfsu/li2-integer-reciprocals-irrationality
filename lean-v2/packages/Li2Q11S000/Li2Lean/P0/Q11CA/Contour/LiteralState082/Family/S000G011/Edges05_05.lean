/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G011.Coordinates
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
def q11EdgeS000G011082P05U : Rat := ((957075147534306342197 : Rat) / 625048627063688702500)
def q11EdgeS000G011082P05LogArgument : Rat := ((916152216268245454275591673229937662786809 : Rat) / 390685786194202201110129185826133506250000)
def q11EdgeS000G011082P05AtanArgument : Rat := ((957075147534306342197 : Rat) / 12624509512500000000)
theorem q11EdgeS000G011082P05U_exact : q11EdgeS000G011082X - pinnedEdge 5 = q11EdgeS000G011082P05U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (28 : Int) * 1250097254127377405000) * (625048627063688702500 : Int) = (957075147534306342197 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 5) = N3.frac (957075147534306342197) (625048627063688702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P05U = N3.frac (957075147534306342197) (625048627063688702500) := rfl
  have hInt9 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (957075147534306342197 : Int) * 625048627063688702500 = (957075147534306342197 : Int) * 625048627063688702500 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 5) = q11EdgeS000G011082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P05LogArgument_exact : q11EdgeS000G011082P05U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P05LogArgument := by
  have hBridge1 : q11EdgeS000G011082P05U = N3.frac (957075147534306342197) (625048627063688702500) := rfl
  have hInt2 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957075147534306342197 : Int) * (957075147534306342197 : Int) * (390685786194202201110129185826133506250000 : Int) = (915992838027814251287935423229937662786809 : Int) * 625048627063688702500 * 625048627063688702500 := rfl
  have hBridge6 : (q11EdgeS000G011082P05U * q11EdgeS000G011082P05U) = N3.frac (915992838027814251287935423229937662786809) (390685786194202201110129185826133506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05U ^ 2) = (q11EdgeS000G011082P05U * q11EdgeS000G011082P05U) := pow_two q11EdgeS000G011082P05U
  have hBridge8 : (q11EdgeS000G011082P05U ^ 2) = N3.frac (915992838027814251287935423229937662786809) (390685786194202201110129185826133506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt10 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5049803805000000 : Int) * (5049803805000000 : Int) * (62509725791072352177620669732181361 : Int) = (25500518468992478025000000000000 : Int) * 250019450825475481 * 250019450825475481 := rfl
  have hBridge14 : (q11EdgeS000G011082Y * q11EdgeS000G011082Y) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G011082Y ^ 2) = (q11EdgeS000G011082Y * q11EdgeS000G011082Y) := pow_two q11EdgeS000G011082Y
  have hBridge16 : (q11EdgeS000G011082Y ^ 2) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := hBridge15.trans hBridge14
  have hInt17 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((915992838027814251287935423229937662786809 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 390685786194202201110129185826133506250000) * (390685786194202201110129185826133506250000 : Int) = (916152216268245454275591673229937662786809 : Int) * 390685786194202201110129185826133506250000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P05U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (916152216268245454275591673229937662786809) (390685786194202201110129185826133506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P05LogArgument = N3.frac (916152216268245454275591673229937662786809) (390685786194202201110129185826133506250000) := rfl
  have hInt23 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916152216268245454275591673229937662786809 : Int) * 390685786194202201110129185826133506250000 = (916152216268245454275591673229937662786809 : Int) * 390685786194202201110129185826133506250000 := rfl
  have hBridge26 : ((q11EdgeS000G011082P05U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P05AtanArgument_exact : q11EdgeS000G011082P05U / q11EdgeS000G011082Y = q11EdgeS000G011082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P05U = N3.frac (957075147534306342197) (625048627063688702500) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (957075147534306342197 : Int) * 250019450825475481 * (12624509512500000000 : Int) = (957075147534306342197 : Int) * 625048627063688702500 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P05U / q11EdgeS000G011082Y) = N3.frac (957075147534306342197) (12624509512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P05AtanArgument = N3.frac (957075147534306342197) (12624509512500000000) := rfl
  have hInt10 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957075147534306342197 : Int) * 12624509512500000000 = (957075147534306342197 : Int) * 12624509512500000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P05U / q11EdgeS000G011082Y) = q11EdgeS000G011082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P05LogK : Int := 1
def q11EdgeS000G011082P05LogDown : Rat := ((161146125959 : Rat) / 137438953472)
def q11EdgeS000G011082P05LogUp : Rat := ((1289169007673 : Rat) / 1099511627776)
def q11EdgeS000G011082P05LogY : Rat := ((23707172487 : Rat) / 298585079431)
theorem q11EdgeS000G011082P05LogK_exact : logRed q11EdgeS000G011082P05LogArgument = q11EdgeS000G011082P05LogK := by
  have hBridge1 : q11EdgeS000G011082P05LogArgument = N3.frac (916152216268245454275591673229937662786809) (390685786194202201110129185826133506250000) := rfl
  have hInt2 : (390685786194202201110129185826133506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-34924552372725018502238964344307557813911 : Int) * 916152216268245454275591673229937662786809 + (81897543215313579179291462727570232723694 : Int) * 390685786194202201110129185826133506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P05LogArgument.num = (916152216268245454275591673229937662786809 : Int) ∧ q11EdgeS000G011082P05LogArgument.den = (390685786194202201110129185826133506250000 : Nat) := N3.canonical hInt2 (-34924552372725018502238964344307557813911) (81897543215313579179291462727570232723694) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916152216268245454275591673229937662786809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916152216268245454275591673229937662786809 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916152216268245454275591673229937662786809 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390685786194202201110129185826133506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390685786194202201110129185826133506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390685786194202201110129185826133506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781371572388404402220258371652267012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916152216268245454275591673229937662786809 : Int) * 1 * (781371572388404402220258371652267012500000 : Int) = (916152216268245454275591673229937662786809 : Int) * 390685786194202201110129185826133506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P05LogArgument / pow2z (1 : Int)) = N3.frac (916152216268245454275591673229937662786809) (781371572388404402220258371652267012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781371572388404402220258371652267012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781371572388404402220258371652267012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916152216268245454275591673229937662786809 : Int) * 3 ≤ (4 : Int) * 781371572388404402220258371652267012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377029640748881246054258466919255061639573 rfl
  have hBridge42 : (q11EdgeS000G011082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781371572388404402220258371652267012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781371572388404402220258371652267012499999 rfl
  have hInt45 : (2 : Int) * 781371572388404402220258371652267012500000 ≤ (916152216268245454275591673229937662786809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185713504027927558386258276385278963360427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916152216268245454275591673229937662786809 : Int) - (Nat.log2 390685786194202201110129185826133506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G011082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G011082P05LogDown_exact : rdn (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK) = q11EdgeS000G011082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogArgument = N3.frac (916152216268245454275591673229937662786809) (390685786194202201110129185826133506250000) := rfl
  have hInt10 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781371572388404402220258371652267012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916152216268245454275591673229937662786809 : Int) * 1 * (781371572388404402220258371652267012500000 : Int) = (916152216268245454275591673229937662786809 : Int) * 390685786194202201110129185826133506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK) = N3.frac (916152216268245454275591673229937662786809) (781371572388404402220258371652267012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781371572388404402220258371652267012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289169007672 : Int) * 781371572388404402220258371652267012500000 ≤ (916152216268245454275591673229937662786809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618929520341540980156603591928324150806784 rfl
  have hInt18 : (916152216268245454275591673229937662786809 : Int) * 1099511627776 < ((1289169007672 : Int)+1) * 781371572388404402220258371652267012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162442052046863422063654779723942861693215 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK)) = N3.frac (1289169007672) 1099511627776 := root129_rdn_cert (1289169007672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P05LogDown = N3.frac (161146125959) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289169007672 : Int) * 137438953472 = (161146125959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK)) = q11EdgeS000G011082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P05LogUp_exact : rup (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK) = q11EdgeS000G011082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogArgument = N3.frac (916152216268245454275591673229937662786809) (390685786194202201110129185826133506250000) := rfl
  have hInt10 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781371572388404402220258371652267012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916152216268245454275591673229937662786809 : Int) * 1 * (781371572388404402220258371652267012500000 : Int) = (916152216268245454275591673229937662786809 : Int) * 390685786194202201110129185826133506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK) = N3.frac (916152216268245454275591673229937662786809) (781371572388404402220258371652267012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781371572388404402220258371652267012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289169007673 : Int)-1) * 781371572388404402220258371652267012500000 < (916152216268245454275591673229937662786809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618929520341540980156603591928324150806783 rfl
  have hInt18 : (916152216268245454275591673229937662786809 : Int) * 1099511627776 ≤ (1289169007673 : Int) * 781371572388404402220258371652267012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162442052046863422063654779723942861693216 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK)) = N3.frac (1289169007673) 1099511627776 := root129_rup_cert (1289169007673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P05LogUp = N3.frac (1289169007673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289169007673 : Int) * 1099511627776 = (1289169007673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P05LogArgument / pow2z q11EdgeS000G011082P05LogK)) = q11EdgeS000G011082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P05LogY_exact : logCoordinate q11EdgeS000G011082P05LogDown = q11EdgeS000G011082P05LogY := by
  have hBridge1 : q11EdgeS000G011082P05LogDown = N3.frac (161146125959) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((161146125959 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (23707172487 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P05LogDown - (1 : Rat)) = N3.frac (23707172487) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((161146125959 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (298585079431 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P05LogDown + (1 : Rat)) = N3.frac (298585079431) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23707172487 : Int) * 137438953472 * (298585079431 : Int) = (23707172487 : Int) * 137438953472 * (298585079431 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P05LogDown - (1 : Rat)) / (q11EdgeS000G011082P05LogDown + (1 : Rat))) = N3.frac (23707172487) (298585079431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P05LogDown = ((q11EdgeS000G011082P05LogDown - (1 : Rat)) / (q11EdgeS000G011082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P05LogDown = N3.frac (23707172487) (298585079431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt23 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23707172487 : Int) * 298585079431 = (23707172487 : Int) * 298585079431 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P05LogDown = q11EdgeS000G011082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P05LogH0 : Rat := ((2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972 : Rat) / 2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385)
def q11EdgeS000G011082P05LogH1 : Rat := ((24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969 : Rat) / 72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355)
def q11EdgeS000G011082P05LogH2 : Rat := ((54810042555730889379971349588795270817371878263739191900355523939785312 : Rat) / 272815688102036675323127578147025524591405163371048896880514309199431185)
def q11EdgeS000G011082P05LogH3 : Rat := ((87861830620412197978567406416931286267386578135 : Rat) / 612016502286990953755244473657529059337389494317)
def q11EdgeS000G011082P05LogH4 : Rat := ((985741816492937700007892 : Rat) / 8826151916222841349092339)
def q11EdgeS000G011082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P05LogP1 : Rat := ((562030027328369765169 : Rat) / 89153049658816579283761)
def q11EdgeS000G011082P05LogP2 : Rat := ((315877751618728065075660161803144205598561 : Rat) / 7948266263467414983834343813734143627758305121)
def q11EdgeS000G011082P05LogP3 : Rat := ((177532781374697731241284482132409784106399796389389530654321809 : Rat) / 708612176888406948891240462719546817120532891872854277611725478440081)
def q11EdgeS000G011082P05LogP4 : Rat := ((99778753967702860736186772013616948812127225608619590077579068243185622336285270721 : Rat) / 63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641)
def q11EdgeS000G011082P05LogP5 : Rat := ((56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849 : Rat) / 5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801)
def q11EdgeS000G011082P05LogP6 : Rat := ((31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481 : Rat) / 502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561)
theorem q11EdgeS000G011082P05LogH6_exact : hsum (q11EdgeS000G011082P05LogY ^ 2) 6 0 = q11EdgeS000G011082P05LogH6 := by
  have hBridge1 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt2 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge6 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge8 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P05LogH5_exact : hsum (q11EdgeS000G011082P05LogY ^ 2) 5 1 = q11EdgeS000G011082P05LogH5 := by
  have hBridge1 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt2 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge6 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge8 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562030027328369765169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89153049658816579283761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH6)) = q11EdgeS000G011082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 5 0 q11EdgeS000G011082P05LogH6 q11EdgeS000G011082P05LogH5 q11EdgeS000G011082P05LogH6_exact hBridge32
theorem q11EdgeS000G011082P05LogH4_exact : hsum (q11EdgeS000G011082P05LogY ^ 2) 4 2 = q11EdgeS000G011082P05LogH4 := by
  have hBridge1 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt2 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge6 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge8 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogH4 = N3.frac (985741816492937700007892) (8826151916222841349092339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (980683546246982372121371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562030027328369765169 : Int) * (1 : Int) * (980683546246982372121371 : Int) = (562030027328369765169 : Int) * 89153049658816579283761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH5) = N3.frac (562030027328369765169) (980683546246982372121371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (980683546246982372121371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8826151916222841349092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 980683546246982372121371 + (562030027328369765169 : Int) * 9) * (8826151916222841349092339 : Int) = (985741816492937700007892 : Int) * 9 * 980683546246982372121371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH5)) = N3.frac (985741816492937700007892) (8826151916222841349092339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8826151916222841349092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8826151916222841349092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (985741816492937700007892 : Int) * 8826151916222841349092339 = (985741816492937700007892 : Int) * 8826151916222841349092339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH5)) = q11EdgeS000G011082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 4 1 q11EdgeS000G011082P05LogH5 q11EdgeS000G011082P05LogH4 q11EdgeS000G011082P05LogH5_exact hBridge32
theorem q11EdgeS000G011082P05LogH3_exact : hsum (q11EdgeS000G011082P05LogY ^ 2) 3 3 = q11EdgeS000G011082P05LogH3 := by
  have hBridge1 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt2 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge6 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge8 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogH3 = N3.frac (87861830620412197978567406416931286267386578135) (612016502286990953755244473657529059337389494317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P05LogH4 = N3.frac (985741816492937700007892) (8826151916222841349092339) := rfl
  have hInt19 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8826151916222841349092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87430928898141564822177781951075579905341356331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562030027328369765169 : Int) * (985741816492937700007892 : Int) * (87430928898141564822177781951075579905341356331 : Int) = (61557388895804736627089209407958051720745972 : Int) * 89153049658816579283761 * 8826151916222841349092339 := rfl
  have hBridge23 : ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH4) = N3.frac (61557388895804736627089209407958051720745972) (87430928898141564822177781951075579905341356331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87430928898141564822177781951075579905341356331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (612016502286990953755244473657529059337389494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87430928898141564822177781951075579905341356331 + (61557388895804736627089209407958051720745972 : Int) * 7) * (612016502286990953755244473657529059337389494317 : Int) = (87861830620412197978567406416931286267386578135 : Int) * 7 * 87430928898141564822177781951075579905341356331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH4)) = N3.frac (87861830620412197978567406416931286267386578135) (612016502286990953755244473657529059337389494317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (612016502286990953755244473657529059337389494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (612016502286990953755244473657529059337389494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87861830620412197978567406416931286267386578135 : Int) * 612016502286990953755244473657529059337389494317 = (87861830620412197978567406416931286267386578135 : Int) * 612016502286990953755244473657529059337389494317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH4)) = q11EdgeS000G011082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 3 2 q11EdgeS000G011082P05LogH4 q11EdgeS000G011082P05LogH3 q11EdgeS000G011082P05LogH4_exact hBridge32
theorem q11EdgeS000G011082P05LogH2_exact : hsum (q11EdgeS000G011082P05LogY ^ 2) 2 4 = q11EdgeS000G011082P05LogH2 := by
  have hBridge1 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt2 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge6 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge8 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogH2 = N3.frac (54810042555730889379971349588795270817371878263739191900355523939785312) (272815688102036675323127578147025524591405163371048896880514309199431185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P05LogH3 = N3.frac (87861830620412197978567406416931286267386578135) (612016502286990953755244473657529059337389494317) := rfl
  have hInt19 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (612016502286990953755244473657529059337389494317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54563137620407335064625515629405104918281032674209779376102861839886237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562030027328369765169 : Int) * (87861830620412197978567406416931286267386578135 : Int) * (54563137620407335064625515629405104918281032674209779376102861839886237 : Int) = (49380987064710863069166791878033179818169117905882504850532419979815 : Int) * 89153049658816579283761 * 612016502286990953755244473657529059337389494317 := rfl
  have hBridge23 : ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH3) = N3.frac (49380987064710863069166791878033179818169117905882504850532419979815) (54563137620407335064625515629405104918281032674209779376102861839886237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54563137620407335064625515629405104918281032674209779376102861839886237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272815688102036675323127578147025524591405163371048896880514309199431185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54563137620407335064625515629405104918281032674209779376102861839886237 + (49380987064710863069166791878033179818169117905882504850532419979815 : Int) * 5) * (272815688102036675323127578147025524591405163371048896880514309199431185 : Int) = (54810042555730889379971349588795270817371878263739191900355523939785312 : Int) * 5 * 54563137620407335064625515629405104918281032674209779376102861839886237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH3)) = N3.frac (54810042555730889379971349588795270817371878263739191900355523939785312) (272815688102036675323127578147025524591405163371048896880514309199431185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272815688102036675323127578147025524591405163371048896880514309199431185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272815688102036675323127578147025524591405163371048896880514309199431185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54810042555730889379971349588795270817371878263739191900355523939785312 : Int) * 272815688102036675323127578147025524591405163371048896880514309199431185 = (54810042555730889379971349588795270817371878263739191900355523939785312 : Int) * 272815688102036675323127578147025524591405163371048896880514309199431185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH3)) = q11EdgeS000G011082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 2 3 q11EdgeS000G011082P05LogH3 q11EdgeS000G011082P05LogH2 q11EdgeS000G011082P05LogH3_exact hBridge32
theorem q11EdgeS000G011082P05LogH1_exact : hsum (q11EdgeS000G011082P05LogY ^ 2) 1 5 = q11EdgeS000G011082P05LogH1 := by
  have hBridge1 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt2 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge6 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge8 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogH1 = N3.frac (24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969) (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P05LogH2 = N3.frac (54810042555730889379971349588795270817371878263739191900355523939785312) (272815688102036675323127578147025524591405163371048896880514309199431185) := rfl
  have hInt19 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272815688102036675323127578147025524591405163371048896880514309199431185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24322350589065091125209141648231755439892769348440159903616701801134454183462167940355907486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562030027328369765169 : Int) * (54810042555730889379971349588795270817371878263739191900355523939785312 : Int) * (24322350589065091125209141648231755439892769348440159903616701801134454183462167940355907486785 : Int) = (30804889715466541565887559609477753031380536601528213495923490321658255521282684597715397728 : Int) * 89153049658816579283761 * 272815688102036675323127578147025524591405163371048896880514309199431185 := rfl
  have hBridge23 : ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH2) = N3.frac (30804889715466541565887559609477753031380536601528213495923490321658255521282684597715397728) (24322350589065091125209141648231755439892769348440159903616701801134454183462167940355907486785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24322350589065091125209141648231755439892769348440159903616701801134454183462167940355907486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24322350589065091125209141648231755439892769348440159903616701801134454183462167940355907486785 + (30804889715466541565887559609477753031380536601528213495923490321658255521282684597715397728 : Int) * 3) * (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 : Int) = (24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969 : Int) * 3 * 24322350589065091125209141648231755439892769348440159903616701801134454183462167940355907486785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH2)) = N3.frac (24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969) (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969 : Int) * 72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 = (24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969 : Int) * 72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH2)) = q11EdgeS000G011082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 1 4 q11EdgeS000G011082P05LogH2 q11EdgeS000G011082P05LogH1 q11EdgeS000G011082P05LogH2_exact hBridge32
theorem q11EdgeS000G011082P05LogH0_exact : hsum (q11EdgeS000G011082P05LogY ^ 2) 0 6 = q11EdgeS000G011082P05LogH0 := by
  have hBridge1 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt2 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge6 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge8 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P05LogH0 = N3.frac (2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972) (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P05LogH1 = N3.frac (24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969) (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355) := rfl
  have hInt19 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562030027328369765169 : Int) * (24414765258211490749906804327060188698986910958244744544104472272099428950026015994149053679969 : Int) * (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) = (4573943728429445617458512783301889243542898557908016409431559590761590974286554924944355863405596421345998603066587 : Int) * 89153049658816579283761 * 72967051767195273375627424944695266319678308045320479710850105403403362550386503821067722460355 := rfl
  have hBridge23 : ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH1) = N3.frac (4573943728429445617458512783301889243542898557908016409431559590761590974286554924944355863405596421345998603066587) (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 + (4573943728429445617458512783301889243542898557908016409431559590761590974286554924944355863405596421345998603066587 : Int) * 1) * (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) = (2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972 : Int) * 1 * 2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH1)) = N3.frac (2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972) (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972 : Int) * 2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 = (2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972 : Int) * 2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P05LogY ^ 2) * q11EdgeS000G011082P05LogH1)) = q11EdgeS000G011082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 0 5 q11EdgeS000G011082P05LogH1 q11EdgeS000G011082P05LogH0 q11EdgeS000G011082P05LogH1_exact hBridge32
theorem q11EdgeS000G011082P05LogP0_exact : (q11EdgeS000G011082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P05LogP0 := by
  have hBridge1 : q11EdgeS000G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P05LogP1_exact : (q11EdgeS000G011082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P05LogP1 := by
  have hBridge1 : q11EdgeS000G011082P05LogP1 = N3.frac (562030027328369765169) (89153049658816579283761) := rfl
  have hBridge2 : q11EdgeS000G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt4 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge8 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge10 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (562030027328369765169 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 1 * 89153049658816579283761 := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogP0 * (q11EdgeS000G011082P05LogY ^ 2)) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (562030027328369765169 : Int) * 89153049658816579283761 = (562030027328369765169 : Int) * 89153049658816579283761 := rfl
  have hBridge19 : (q11EdgeS000G011082P05LogP0 * (q11EdgeS000G011082P05LogY ^ 2)) = q11EdgeS000G011082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 0 q11EdgeS000G011082P05LogP0 q11EdgeS000G011082P05LogP1 q11EdgeS000G011082P05LogP0_exact hBridge19
theorem q11EdgeS000G011082P05LogP2_exact : (q11EdgeS000G011082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P05LogP2 := by
  have hBridge1 : q11EdgeS000G011082P05LogP2 = N3.frac (315877751618728065075660161803144205598561) (7948266263467414983834343813734143627758305121) := rfl
  have hBridge2 : q11EdgeS000G011082P05LogP1 = N3.frac (562030027328369765169) (89153049658816579283761) := rfl
  have hBridge3 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt4 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge8 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge10 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge9.trans hBridge8
  have hInt11 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7948266263467414983834343813734143627758305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562030027328369765169 : Int) * (562030027328369765169 : Int) * (7948266263467414983834343813734143627758305121 : Int) = (315877751618728065075660161803144205598561 : Int) * 89153049658816579283761 * 89153049658816579283761 := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogP1 * (q11EdgeS000G011082P05LogY ^ 2)) = N3.frac (315877751618728065075660161803144205598561) (7948266263467414983834343813734143627758305121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7948266263467414983834343813734143627758305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7948266263467414983834343813734143627758305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315877751618728065075660161803144205598561 : Int) * 7948266263467414983834343813734143627758305121 = (315877751618728065075660161803144205598561 : Int) * 7948266263467414983834343813734143627758305121 := rfl
  have hBridge19 : (q11EdgeS000G011082P05LogP1 * (q11EdgeS000G011082P05LogY ^ 2)) = q11EdgeS000G011082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 1 q11EdgeS000G011082P05LogP1 q11EdgeS000G011082P05LogP2 q11EdgeS000G011082P05LogP1_exact hBridge19
theorem q11EdgeS000G011082P05LogP3_exact : (q11EdgeS000G011082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P05LogP3 := by
  have hBridge1 : q11EdgeS000G011082P05LogP3 = N3.frac (177532781374697731241284482132409784106399796389389530654321809) (708612176888406948891240462719546817120532891872854277611725478440081) := rfl
  have hBridge2 : q11EdgeS000G011082P05LogP2 = N3.frac (315877751618728065075660161803144205598561) (7948266263467414983834343813734143627758305121) := rfl
  have hBridge3 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt4 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge8 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge10 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge9.trans hBridge8
  have hInt11 : (7948266263467414983834343813734143627758305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708612176888406948891240462719546817120532891872854277611725478440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315877751618728065075660161803144205598561 : Int) * (562030027328369765169 : Int) * (708612176888406948891240462719546817120532891872854277611725478440081 : Int) = (177532781374697731241284482132409784106399796389389530654321809 : Int) * 7948266263467414983834343813734143627758305121 * 89153049658816579283761 := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogP2 * (q11EdgeS000G011082P05LogY ^ 2)) = N3.frac (177532781374697731241284482132409784106399796389389530654321809) (708612176888406948891240462719546817120532891872854277611725478440081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708612176888406948891240462719546817120532891872854277611725478440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708612176888406948891240462719546817120532891872854277611725478440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177532781374697731241284482132409784106399796389389530654321809 : Int) * 708612176888406948891240462719546817120532891872854277611725478440081 = (177532781374697731241284482132409784106399796389389530654321809 : Int) * 708612176888406948891240462719546817120532891872854277611725478440081 := rfl
  have hBridge19 : (q11EdgeS000G011082P05LogP2 * (q11EdgeS000G011082P05LogY ^ 2)) = q11EdgeS000G011082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 2 q11EdgeS000G011082P05LogP2 q11EdgeS000G011082P05LogP3 q11EdgeS000G011082P05LogP2_exact hBridge19
theorem q11EdgeS000G011082P05LogP4_exact : (q11EdgeS000G011082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P05LogP4 := by
  have hBridge1 : q11EdgeS000G011082P05LogP4 = N3.frac (99778753967702860736186772013616948812127225608619590077579068243185622336285270721) (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641) := rfl
  have hBridge2 : q11EdgeS000G011082P05LogP3 = N3.frac (177532781374697731241284482132409784106399796389389530654321809) (708612176888406948891240462719546817120532891872854277611725478440081) := rfl
  have hBridge3 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt4 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge8 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge10 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge9.trans hBridge8
  have hInt11 : (708612176888406948891240462719546817120532891872854277611725478440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177532781374697731241284482132409784106399796389389530654321809 : Int) * (562030027328369765169 : Int) * (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 : Int) = (99778753967702860736186772013616948812127225608619590077579068243185622336285270721 : Int) * 708612176888406948891240462719546817120532891872854277611725478440081 * 89153049658816579283761 := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogP3 * (q11EdgeS000G011082P05LogY ^ 2)) = N3.frac (99778753967702860736186772013616948812127225608619590077579068243185622336285270721) (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99778753967702860736186772013616948812127225608619590077579068243185622336285270721 : Int) * 63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 = (99778753967702860736186772013616948812127225608619590077579068243185622336285270721 : Int) * 63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 := rfl
  have hBridge19 : (q11EdgeS000G011082P05LogP3 * (q11EdgeS000G011082P05LogY ^ 2)) = q11EdgeS000G011082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 3 q11EdgeS000G011082P05LogP3 q11EdgeS000G011082P05LogP4 q11EdgeS000G011082P05LogP3_exact hBridge19
theorem q11EdgeS000G011082P05LogP5_exact : (q11EdgeS000G011082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P05LogP5 := by
  have hBridge1 : q11EdgeS000G011082P05LogP5 = N3.frac (56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849) (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801) := rfl
  have hBridge2 : q11EdgeS000G011082P05LogP4 = N3.frac (99778753967702860736186772013616948812127225608619590077579068243185622336285270721) (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641) := rfl
  have hBridge3 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt4 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge8 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge10 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge9.trans hBridge8
  have hInt11 : (63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99778753967702860736186772013616948812127225608619590077579068243185622336285270721 : Int) * (562030027328369765169 : Int) * (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 : Int) = (56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849 : Int) * 63174936594974262662880887398004559584137063242701714035368056626323257619382254390534824641 * 89153049658816579283761 := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogP4 * (q11EdgeS000G011082P05LogY ^ 2)) = N3.frac (56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849) (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849 : Int) * 5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 = (56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849 : Int) * 5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 := rfl
  have hBridge19 : (q11EdgeS000G011082P05LogP4 * (q11EdgeS000G011082P05LogY ^ 2)) = q11EdgeS000G011082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 4 q11EdgeS000G011082P05LogP4 q11EdgeS000G011082P05LogP5 q11EdgeS000G011082P05LogP4_exact hBridge19
theorem q11EdgeS000G011082P05LogP6_exact : (q11EdgeS000G011082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P05LogP6 := by
  have hBridge1 : q11EdgeS000G011082P05LogP6 = N3.frac (31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481) (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561) := rfl
  have hBridge2 : q11EdgeS000G011082P05LogP5 = N3.frac (56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849) (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801) := rfl
  have hBridge3 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hInt4 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge8 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge10 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge9.trans hBridge8
  have hInt11 : (5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56078655819258721956766306742167138895173021288004070216484593715380139018718901974069054961448361316849 : Int) * (562030027328369765169 : Int) * (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 : Int) = (31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481 : Int) * 5632238259444329216892125739090891270347310082560699308596863246471121225203054524689031193638891447461075513954801 * 89153049658816579283761 := rfl
  have hBridge15 : (q11EdgeS000G011082P05LogP5 * (q11EdgeS000G011082P05LogY ^ 2)) = N3.frac (31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481) (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481 : Int) * 502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 = (31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481 : Int) * 502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 := rfl
  have hBridge19 : (q11EdgeS000G011082P05LogP5 * (q11EdgeS000G011082P05LogY ^ 2)) = q11EdgeS000G011082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05LogY ^ 2) 5 q11EdgeS000G011082P05LogP5 q11EdgeS000G011082P05LogP6 q11EdgeS000G011082P05LogP5_exact hBridge19
def q11EdgeS000G011082P05LogPositive : QI := ⟨((468545282963 : Rat) / 549755813888), ((117136320741 : Rat) / 137438953472)⟩
theorem q11EdgeS000G011082P05LogPositive_exact : logPos q11EdgeS000G011082P05LogArgument q11EdgeS000G011082P05LogK = q11EdgeS000G011082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P05LogArgument q11EdgeS000G011082P05LogK q11EdgeS000G011082P05LogDown q11EdgeS000G011082P05LogUp q11EdgeS000G011082P05LogY q11EdgeS000G011082P05LogH0 q11EdgeS000G011082P05LogP6 q11EdgeS000G011082P05LogPositive
    q11EdgeS000G011082P05LogDown_exact q11EdgeS000G011082P05LogUp_exact q11EdgeS000G011082P05LogY_exact q11EdgeS000G011082P05LogH0_exact q11EdgeS000G011082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P05LogDown = N3.frac (161146125959) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G011082P05LogUp = N3.frac (1289169007673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P05LogY = N3.frac (23707172487) (298585079431) := rfl
  have hBridge7 : q11EdgeS000G011082P05LogH0 = N3.frac (2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972) (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385) := rfl
  have hBridge8 : q11EdgeS000G011082P05LogP6 = N3.frac (31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481) (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (161146125959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161146125958 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (298585079431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298585079430 rfl
  have hInt15 : (0 : Int) * 298585079431 ≤ (23707172487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23707172487 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G011082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23707172487 : Int) * (2172985673614496194120926922333295028327257280343777250219223909482143262677462546930221365414378803693860071475664972 : Int) * (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 : Int) = (51515346176158746017629849884077477739613839428736441928053699785367645174739554047557090262971334529127053457315738114228025364 : Int) * 298585079431 * 2168411729886066748503468409549993139083714381785869233809792349891381671703175992005277009550973207272514072872598385 := rfl
  have hBridge21 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0) = N3.frac (51515346176158746017629849884077477739613839428736441928053699785367645174739554047557090262971334529127053457315738114228025364) (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51515346176158746017629849884077477739613839428736441928053699785367645174739554047557090262971334529127053457315738114228025364 : Int) * (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 : Int) = (103030692352317492035259699768154955479227678857472883856107399570735290349479108095114180525942669058254106914631476228456050728 : Int) * 1 * 647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) = N3.frac (103030692352317492035259699768154955479227678857472883856107399570735290349479108095114180525942669058254106914631476228456050728) (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (149928889382755942309864805623533897835421711086450450277754896066375788976393676306007093669706694028507198547330768928650558789283785564929063826791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23707172487 : Int) * (31517888462636221663710022047588895427303688153325073467846866504642362878980087455039684196293892575094951778656569733032481 : Int) * (149928889382755942309864805623533897835421711086450450277754896066375788976393676306007093669706694028507198547330768928650558789283785564929063826791 : Int) = (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247 : Int) * 298585079431 * 502131217234526939243952290092133039259180031450077439143472804933896278353160374553729700059959102318923396195142039125620004361107286561 := rfl
  have hBridge31 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) = N3.frac (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247) (149928889382755942309864805623533897835421711086450450277754896066375788976393676306007093669706694028507198547330768928650558789283785564929063826791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (298585079431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23707172487 : Int) * (23707172487 : Int) * (89153049658816579283761 : Int) = (562030027328369765169 : Int) * 298585079431 * 298585079431 := rfl
  have hBridge36 : (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) = N3.frac (562030027328369765169) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G011082P05LogY ^ 2) = (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogY) := pow_two q11EdgeS000G011082P05LogY
  have hBridge38 : (q11EdgeS000G011082P05LogY ^ 2) = N3.frac (562030027328369765169) (89153049658816579283761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 89153049658816579283761 - (562030027328369765169 : Int) * 1) * (89153049658816579283761 : Int) = (88591019631488209518592 : Int) * 1 * 89153049658816579283761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2)) = N3.frac (88591019631488209518592) (89153049658816579283761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (149928889382755942309864805623533897835421711086450450277754896066375788976393676306007093669706694028507198547330768928650558789283785564929063826791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (89153049658816579283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148983722188592895434375898830271748655665022011995868822133236441193261976979755928594686320805453543879514905616828337220678222402496856548811210752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88591019631488209518592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247 : Int) * 89153049658816579283761 * (148983722188592895434375898830271748655665022011995868822133236441193261976979755928594686320805453543879514905616828337220678222402496856548811210752 : Int) = (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247 : Int) * 149928889382755942309864805623533897835421711086450450277754896066375788976393676306007093669706694028507198547330768928650558789283785564929063826791 * (88591019631488209518592 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))) = N3.frac (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247) (148983722188592895434375898830271748655665022011995868822133236441193261976979755928594686320805453543879514905616828337220678222402496856548811210752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (148983722188592895434375898830271748655665022011995868822133236441193261976979755928594686320805453543879514905616828337220678222402496856548811210752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247 : Int) * (74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 : Int) = (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247 : Int) * 1 * 148983722188592895434375898830271748655665022011995868822133236441193261976979755928594686320805453543879514905616828337220678222402496856548811210752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2)))) = N3.frac (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247) (74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G011082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G011082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G011082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G011082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1289169007673 : Int) * 137438953472 - (161146125959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G011082P05LogUp - q11EdgeS000G011082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289169007672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (161146125959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1289169007672 : Int) = (1 : Int) * 1099511627776 * (161146125959 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G011082P05LogUp - q11EdgeS000G011082P05LogDown) / q11EdgeS000G011082P05LogDown) = N3.frac (1) (1289169007672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((103030692352317492035259699768154955479227678857472883856107399570735290349479108095114180525942669058254106914631476228456050728 : Int) * 74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 - (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247 : Int) * 647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935) * (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) = (651971006344957551852848720155809698309350319128601353859799127363543312432561828898835079735328014010082273477485464019096421577345797741963799103199 : Int) * 647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 * 74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) = N3.frac (651971006344957551852848720155809698309350319128601353859799127363543312432561828898835079735328014010082273477485464019096421577345797741963799103199) (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G011082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((651971006344957551852848720155809698309350319128601353859799127363543312432561828898835079735328014010082273477485464019096421577345797741963799103199 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680) * (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 : Int) = (333006982652145779459978461413030286993588726126029987476174721429456149739865372828201002634356938665138497036869082288585056231913644543697662108708766172124986031 : Int) * 4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) + ((q11EdgeS000G011082P05LogK : Rat) * L2.lo)) = N3.frac (333006982652145779459978461413030286993588726126029987476174721429456149739865372828201002634356938665138497036869082288585056231913644543697662108708766172124986031) (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((103030692352317492035259699768154955479227678857472883856107399570735290349479108095114180525942669058254106914631476228456050728 : Int) * 74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 + (747200018209744161715539601032762866360894104382136019284192912728019283019226839934970650671547277422424622219558743796744568640550247 : Int) * 647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935) * (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) = (651971006345039743854851792013598407665463923043901052211281162325664573652961911019967194687720860781656143678001930727540573039163439644514259630369 : Int) * 647455388607143356682076015444483940398815889244050824810475959537934340667830368627867856867935480736816441311730111128587318935 * 74491861094296447717187949415135874327832511005997934411066618220596630988489877964297343160402726771939757452808414168610339111201248428274405605376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) = N3.frac (651971006345039743854851792013598407665463923043901052211281162325664573652961911019967194687720860781656143678001930727540573039163439644514259630369) (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289169007672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((651971006345039743854851792013598407665463923043901052211281162325664573652961911019967194687720860781656143678001930727540573039163439644514259630369 : Int) * 1289169007672 + (1 : Int) * 4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680) * (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) = (651971006348217800677350822538093470014858265246884055001484998274376367532287222179468513810614937169607448684633547411642269231707128999378427115809 : Int) * 4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 * 1289169007672 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) + ((q11EdgeS000G011082P05LogUp - q11EdgeS000G011082P05LogDown) / q11EdgeS000G011082P05LogDown)) = N3.frac (651971006348217800677350822538093470014858265246884055001484998274376367532287222179468513810614937169607448684633547411642269231707128999378427115809) (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G011082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((651971006348217800677350822538093470014858265246884055001484998274376367532287222179468513810614937169607448684633547411642269231707128999378427115809 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680) * (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 : Int) = (333006982652456701017271319035412458274445171756686723299778986548642831629621962458591765800751541101925294472722108999572388987409268517228259477304468215997351249 : Int) * 4097052360186304624445337217832473088030788105329886392608664002132814704366943288036353873822149972456686659904462779273568651116068663555092308295680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) + ((q11EdgeS000G011082P05LogUp - q11EdgeS000G011082P05LogDown) / q11EdgeS000G011082P05LogDown)) + ((q11EdgeS000G011082P05LogK : Rat) * L2.hi)) = N3.frac (333006982652456701017271319035412458274445171756686723299778986548642831629621962458591765800751541101925294472722108999572388987409268517228259477304468215997351249) (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937090565926 : Int) * 390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 ≤ (333006982652145779459978461413030286993588726126029987476174721429456149739865372828201002634356938665138497036869082288585056231913644543697662108708766172124986031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337869796732527718842917918716874015427382364570674382707381796065644509866060286767023402334774818735740145699578392742661489731271722928337791433707987866071597056 rfl
  have hInt114 : (333006982652145779459978461413030286993588726126029987476174721429456149739865372828201002634356938665138497036869082288585056231913644543697662108708766172124986031 : Int) * 1099511627776 < ((937090565926 : Int)+1) * 390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52855564155601002818205091711790486528678817959717920054522348424865925654773995920769745116830975451489645932545819453075266699932945455746176566292012133928402943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) + ((q11EdgeS000G011082P05LogK : Rat) * L2.lo))) = N3.frac (937090565926) 1099511627776 := root129_rdn_cert (937090565926 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937090565928 : Int)-1) * 390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 < (333006982652456701017271319035412458274445171756686723299778986548642831629621962458591765800751541101925294472722108999572388987409268517228259477304468215997351249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289006303414117725505825184063918916216351675350219624398684905401701719278616212116663521294996816309254696161543922658481658081503305030576440929302435092416692223 rfl
  have hInt118 : (333006982652456701017271319035412458274445171756686723299778986548642831629621962458591765800751541101925294472722108999572388987409268517228259477304468215997351249 : Int) * 1099511627776 ≤ (937090565928 : Int) * 390725360888128721661123010428664501956061182530392302761904144490510435520834282687793147451605794187229791632124212195736756431204668384083968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101719057474010996155297826364745585739709507180172678363219239088808716242218070571129626156608977877975095470580289537255098349701363353507527070697564907583307776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) + ((q11EdgeS000G011082P05LogUp - q11EdgeS000G011082P05LogDown) / q11EdgeS000G011082P05LogDown)) + ((q11EdgeS000G011082P05LogK : Rat) * L2.hi))) = N3.frac (937090565928) 1099511627776 := root129_rup_cert (937090565928 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G011082P05LogPositive.lo = N3.frac (468545282963) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G011082P05LogPositive.hi = N3.frac (117136320741) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937090565926 : Int) * 549755813888 = (468545282963 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) + ((q11EdgeS000G011082P05LogK : Rat) * L2.lo))) = q11EdgeS000G011082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937090565928 : Int) * 137438953472 = (117136320741 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P05LogY * q11EdgeS000G011082P05LogP6) / ((1 : Rat) - (q11EdgeS000G011082P05LogY ^ 2))))) + ((q11EdgeS000G011082P05LogUp - q11EdgeS000G011082P05LogDown) / q11EdgeS000G011082P05LogDown)) + ((q11EdgeS000G011082P05LogK : Rat) * L2.hi))) = q11EdgeS000G011082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G011082P05LogValue : QI := ⟨((468545282963 : Rat) / 549755813888), ((117136320741 : Rat) / 137438953472)⟩
theorem q11EdgeS000G011082P05LogValue_exact : logI q11EdgeS000G011082P05LogArgument = q11EdgeS000G011082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P05LogArgument q11EdgeS000G011082P05LogK q11EdgeS000G011082P05LogPositive q11EdgeS000G011082P05LogValue q11EdgeS000G011082P05LogK_exact q11EdgeS000G011082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P05LogArgument = N3.frac (916152216268245454275591673229937662786809) (390685786194202201110129185826133506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390685786194202201110129185826133506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390685786194202201110129185826133506249999 rfl
  have hInt7 : (0 : Int) * 390685786194202201110129185826133506250000 < (916152216268245454275591673229937662786809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916152216268245454275591673229937662786808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P05LogPositive.lo = N3.frac (468545282963) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G011082P05LogPositive.hi = N3.frac (117136320741) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G011082P05LogValue.lo = N3.frac (468545282963) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G011082P05LogValue.hi = N3.frac (117136320741) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468545282963 : Int) * 549755813888 = (468545282963 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G011082P05LogPositive.lo = q11EdgeS000G011082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117136320741 : Int) * 137438953472 = (117136320741 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G011082P05LogPositive.hi = q11EdgeS000G011082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P05AtanMagnitude : Rat := ((957075147534306342197 : Rat) / 12624509512500000000)
def q11EdgeS000G011082P05AtanReduced : Rat := ((12624509512500000000 : Rat) / 957075147534306342197)
def q11EdgeS000G011082P05AtanRatio : Rat := ((12624509512500000000 : Rat) / 957075147534306342197)
def q11EdgeS000G011082P05AtanDown : Rat := ((14503349125 : Rat) / 1099511627776)
def q11EdgeS000G011082P05AtanUp : Rat := ((7251674563 : Rat) / 549755813888)
def q11EdgeS000G011082P05AtanIndex : Nat := 0
theorem q11EdgeS000G011082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P05AtanArgument = q11EdgeS000G011082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P05AtanArgument = N3.frac (957075147534306342197) (12624509512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt5 : (0 : Int) * 12624509512500000000 ≤ (957075147534306342197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957075147534306342197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P05AtanMagnitude = N3.frac (957075147534306342197) (12624509512500000000) := rfl
  have hInt8 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957075147534306342197 : Int) * 12624509512500000000 = (957075147534306342197 : Int) * 12624509512500000000 := rfl
  have hBridge11 : q11EdgeS000G011082P05AtanArgument = q11EdgeS000G011082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P05AtanMagnitude = q11EdgeS000G011082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P05AtanMagnitude = N3.frac (957075147534306342197) (12624509512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt5 : (1 : Int) * 12624509512500000000 < (957075147534306342197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944450638021806342196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12624509512500000000 * (957075147534306342197 : Int) = (12624509512500000000 : Int) * 1 * (957075147534306342197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P05AtanMagnitude) = N3.frac (12624509512500000000) (957075147534306342197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P05AtanReduced = N3.frac (12624509512500000000) (957075147534306342197) := rfl
  have hInt14 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12624509512500000000 : Int) * 957075147534306342197 = (12624509512500000000 : Int) * 957075147534306342197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P05AtanMagnitude) = q11EdgeS000G011082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P05AtanIndex_exact : atIdx q11EdgeS000G011082P05AtanReduced = q11EdgeS000G011082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P05AtanReduced = N3.frac (12624509512500000000) (957075147534306342197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (957075147534306342197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957075147534306342196 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12624509512500000000 : Int) * 8 < (1 : Int) * 957075147534306342197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856079071434306342196 rfl
  have hBridge13 : q11EdgeS000G011082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P05AtanIndex]
theorem q11EdgeS000G011082P05AtanRatio_exact : (q11EdgeS000G011082P05AtanReduced - (q11EdgeS000G011082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P05AtanReduced * ((q11EdgeS000G011082P05AtanIndex : Rat) / 4)) = q11EdgeS000G011082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P05AtanReduced = N3.frac (12624509512500000000) (957075147534306342197) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12624509512500000000 : Int) * 1 - (0 : Int) * 957075147534306342197) * (957075147534306342197 : Int) = (12624509512500000000 : Int) * 957075147534306342197 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P05AtanReduced - ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (12624509512500000000) (957075147534306342197) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12624509512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 957075147534306342197 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P05AtanReduced * ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P05AtanReduced * ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12624509512500000000 : Int) * 1 * (957075147534306342197 : Int) = (12624509512500000000 : Int) * 957075147534306342197 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P05AtanReduced - ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P05AtanReduced * ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12624509512500000000) (957075147534306342197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P05AtanRatio = N3.frac (12624509512500000000) (957075147534306342197) := rfl
  have hInt35 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (957075147534306342197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12624509512500000000 : Int) * 957075147534306342197 = (12624509512500000000 : Int) * 957075147534306342197 := rfl
  have hBridge38 : ((q11EdgeS000G011082P05AtanReduced - ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P05AtanReduced * ((q11EdgeS000G011082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P05AtanDown_exact : rdn q11EdgeS000G011082P05AtanRatio = q11EdgeS000G011082P05AtanDown := by
  have hBridge1 : q11EdgeS000G011082P05AtanRatio = N3.frac (12624509512500000000) (957075147534306342197) := rfl
  have hInt2 : 0 < (957075147534306342197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14503349125 : Int) * 957075147534306342197 ≤ (12624509512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411543423615189472375 rfl
  have hInt4 : (12624509512500000000 : Int) * 1099511627776 < ((14503349125 : Int)+1) * 957075147534306342197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545531723919116869821 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P05AtanRatio) = N3.frac (14503349125) 1099511627776 := root129_rdn_cert (14503349125 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14503349125 : Int) * 1099511627776 = (14503349125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P05AtanRatio) = q11EdgeS000G011082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P05AtanUp_exact : rup q11EdgeS000G011082P05AtanRatio = q11EdgeS000G011082P05AtanUp := by
  have hBridge1 : q11EdgeS000G011082P05AtanRatio = N3.frac (12624509512500000000) (957075147534306342197) := rfl
  have hInt2 : 0 < (957075147534306342197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14503349126 : Int)-1) * 957075147534306342197 < (12624509512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411543423615189472374 rfl
  have hInt4 : (12624509512500000000 : Int) * 1099511627776 ≤ (14503349126 : Int) * 957075147534306342197 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545531723919116869822 rfl
  have hBridge5 : (rup q11EdgeS000G011082P05AtanRatio) = N3.frac (14503349126) 1099511627776 := root129_rup_cert (14503349126 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P05AtanUp = N3.frac (7251674563) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14503349126 : Int) * 549755813888 = (7251674563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P05AtanRatio) = q11EdgeS000G011082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P05AtanH0 : Rat := ((1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G011082P05AtanH1 : Rat := ((493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G011082P05AtanH2 : Rat := ((1224272862253848003341848238078719297349480892422111124560043664611320582893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G011082P05AtanH3 : Rat := ((144669084238814922423701053073977680230448458113999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G011082P05AtanH4 : Rat := ((13296290891538346177377311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P05AtanP1 : Rat := ((210347135841638265625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082P05AtanP2 : Rat := ((44245917556780621469530438914258056640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082P05AtanP3 : Rat := ((9307002030754060863110797333131930255964352234073638916015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082P05AtanP4 : Rat := ((1957701220441427639503184102344204116029951284506539051120723819792270660400390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082P05AtanP5 : Rat := ((411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082P05AtanP6 : Rat := ((86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082P05AtanH6_exact : hsum (-q11EdgeS000G011082P05AtanDown ^ 2) 6 0 = q11EdgeS000G011082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge8 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (-210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P05AtanH5_exact : hsum (-q11EdgeS000G011082P05AtanDown ^ 2) 5 1 = q11EdgeS000G011082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge8 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (-210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-210347135841638265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH6)) = q11EdgeS000G011082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P05AtanDown ^ 2) 5 0 q11EdgeS000G011082P05AtanH6 q11EdgeS000G011082P05AtanH5 q11EdgeS000G011082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a399bc4ab8ee106 : q11EdgeS000G011082P05AtanH4 = N3.frac (13296290891538346177377311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanH4_exact : hsum (-q11EdgeS000G011082P05AtanDown ^ 2) 4 2 = q11EdgeS000G011082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge8 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (-210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P05AtanH4 = N3.frac (13296290891538346177377311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a399bc4ab8ee106
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-210347135841638265625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-210347135841638265625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH5) = N3.frac (-210347135841638265625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-210347135841638265625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296290891538346177377311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH5)) = N3.frac (13296290891538346177377311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296290891538346177377311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296290891538346177377311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH5)) = q11EdgeS000G011082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P05AtanDown ^ 2) 4 1 q11EdgeS000G011082P05AtanH5 q11EdgeS000G011082P05AtanH4 q11EdgeS000G011082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_727de52696e42647 : q11EdgeS000G011082P05AtanH3 = N3.frac (144669084238814922423701053073977680230448458113999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanH3_exact : hsum (-q11EdgeS000G011082P05AtanDown ^ 2) 3 3 = q11EdgeS000G011082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge8 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (-210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P05AtanH3 = N3.frac (144669084238814922423701053073977680230448458113999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_727de52696e42647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P05AtanH4 = N3.frac (13296290891538346177377311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a399bc4ab8ee106
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-210347135841638265625 : Int) * (13296290891538346177377311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2796836706352354066249337847762673641266234375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH4) = N3.frac (-2796836706352354066249337847762673641266234375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2796836706352354066249337847762673641266234375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144669084238814922423701053073977680230448458113999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH4)) = N3.frac (144669084238814922423701053073977680230448458113999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144669084238814922423701053073977680230448458113999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144669084238814922423701053073977680230448458113999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH4)) = q11EdgeS000G011082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P05AtanDown ^ 2) 3 2 q11EdgeS000G011082P05AtanH4 q11EdgeS000G011082P05AtanH3 q11EdgeS000G011082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_359860a8671b0e63 : q11EdgeS000G011082P05AtanH2 = N3.frac (1224272862253848003341848238078719297349480892422111124560043664611320582893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanH2_exact : hsum (-q11EdgeS000G011082P05AtanDown ^ 2) 2 4 = q11EdgeS000G011082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge8 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (-210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P05AtanH2 = N3.frac (1224272862253848003341848238078719297349480892422111124560043664611320582893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_359860a8671b0e63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P05AtanH3 = N3.frac (144669084238814922423701053073977680230448458113999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_727de52696e42647
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-210347135841638265625 : Int) * (144669084238814922423701053073977680230448458113999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-30430727514467411875385987224646823793089622538562683645886576892984375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH3) = N3.frac (-30430727514467411875385987224646823793089622538562683645886576892984375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-30430727514467411875385987224646823793089622538562683645886576892984375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224272862253848003341848238078719297349480892422111124560043664611320582893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH3)) = N3.frac (1224272862253848003341848238078719297349480892422111124560043664611320582893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224272862253848003341848238078719297349480892422111124560043664611320582893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224272862253848003341848238078719297349480892422111124560043664611320582893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH3)) = q11EdgeS000G011082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P05AtanDown ^ 2) 2 3 q11EdgeS000G011082P05AtanH3 q11EdgeS000G011082P05AtanH2 q11EdgeS000G011082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ac4e13fc3abf278 : q11EdgeS000G011082P05AtanH1 = N3.frac (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanH1_exact : hsum (-q11EdgeS000G011082P05AtanDown ^ 2) 1 5 = q11EdgeS000G011082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge8 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (-210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P05AtanH1 = N3.frac (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ac4e13fc3abf278
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P05AtanH2 = N3.frac (1224272862253848003341848238078719297349480892422111124560043664611320582893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_359860a8671b0e63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-210347135841638265625 : Int) * (1224272862253848003341848238078719297349480892422111124560043664611320582893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-51504458012748291733502272899931772749042358220134008699011226520325132847162721336385712990625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH2) = N3.frac (-51504458012748291733502272899931772749042358220134008699011226520325132847162721336385712990625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-51504458012748291733502272899931772749042358220134008699011226520325132847162721336385712990625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH2)) = N3.frac (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH2)) = q11EdgeS000G011082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P05AtanDown ^ 2) 1 4 q11EdgeS000G011082P05AtanH2 q11EdgeS000G011082P05AtanH1 q11EdgeS000G011082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3fd228e8a1bb41a : q11EdgeS000G011082P05AtanH0 = N3.frac (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanH0_exact : hsum (-q11EdgeS000G011082P05AtanDown ^ 2) 0 6 = q11EdgeS000G011082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge8 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (-210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P05AtanH0 = N3.frac (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3fd228e8a1bb41a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P05AtanH1 = N3.frac (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ac4e13fc3abf278
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-210347135841638265625 : Int) * (493361500839717480741516511852266606700475702306166655849067600180412431522480804333967856369358431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-103777178636166584176282475429602119943258290205707422841798279090290754878360781247915544126381737658151124260811234375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH1) = N3.frac (-103777178636166584176282475429602119943258290205707422841798279090290754878360781247915544126381737658151124260811234375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-103777178636166584176282475429602119943258290205707422841798279090290754878360781247915544126381737658151124260811234375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH1)) = N3.frac (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P05AtanDown ^ 2)) * q11EdgeS000G011082P05AtanH1)) = q11EdgeS000G011082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P05AtanDown ^ 2) 0 5 q11EdgeS000G011082P05AtanH1 q11EdgeS000G011082P05AtanH0 q11EdgeS000G011082P05AtanH1_exact hBridge33
theorem q11EdgeS000G011082P05AtanP0_exact : (q11EdgeS000G011082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ee9f42b581134c9 : q11EdgeS000G011082P05AtanP1 = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanP1_exact : (q11EdgeS000G011082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P05AtanP1 = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ee9f42b581134c9
  have hBridge2 : q11EdgeS000G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge10 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (210347135841638265625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05AtanP0 * (q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210347135841638265625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (210347135841638265625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P05AtanP0 * (q11EdgeS000G011082P05AtanDown ^ 2)) = q11EdgeS000G011082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05AtanDown ^ 2) 0 q11EdgeS000G011082P05AtanP0 q11EdgeS000G011082P05AtanP1 q11EdgeS000G011082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2892943156dbcc9 : q11EdgeS000G011082P05AtanP2 = N3.frac (44245917556780621469530438914258056640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanP2_exact : (q11EdgeS000G011082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P05AtanP2 = N3.frac (44245917556780621469530438914258056640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2892943156dbcc9
  have hBridge2 : q11EdgeS000G011082P05AtanP1 = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ee9f42b581134c9
  have hBridge3 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge10 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210347135841638265625 : Int) * (210347135841638265625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (44245917556780621469530438914258056640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05AtanP1 * (q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (44245917556780621469530438914258056640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44245917556780621469530438914258056640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (44245917556780621469530438914258056640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P05AtanP1 * (q11EdgeS000G011082P05AtanDown ^ 2)) = q11EdgeS000G011082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05AtanDown ^ 2) 1 q11EdgeS000G011082P05AtanP1 q11EdgeS000G011082P05AtanP2 q11EdgeS000G011082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e075acbc39a531b : q11EdgeS000G011082P05AtanP3 = N3.frac (9307002030754060863110797333131930255964352234073638916015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanP3_exact : (q11EdgeS000G011082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P05AtanP3 = N3.frac (9307002030754060863110797333131930255964352234073638916015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e075acbc39a531b
  have hBridge2 : q11EdgeS000G011082P05AtanP2 = N3.frac (44245917556780621469530438914258056640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2892943156dbcc9
  have hBridge3 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge10 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44245917556780621469530438914258056640625 : Int) * (210347135841638265625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9307002030754060863110797333131930255964352234073638916015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05AtanP2 * (q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (9307002030754060863110797333131930255964352234073638916015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9307002030754060863110797333131930255964352234073638916015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9307002030754060863110797333131930255964352234073638916015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P05AtanP2 * (q11EdgeS000G011082P05AtanDown ^ 2)) = q11EdgeS000G011082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05AtanDown ^ 2) 2 q11EdgeS000G011082P05AtanP2 q11EdgeS000G011082P05AtanP3 q11EdgeS000G011082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d0025bf5562b6c6 : q11EdgeS000G011082P05AtanP4 = N3.frac (1957701220441427639503184102344204116029951284506539051120723819792270660400390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanP4_exact : (q11EdgeS000G011082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P05AtanP4 = N3.frac (1957701220441427639503184102344204116029951284506539051120723819792270660400390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d0025bf5562b6c6
  have hBridge2 : q11EdgeS000G011082P05AtanP3 = N3.frac (9307002030754060863110797333131930255964352234073638916015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e075acbc39a531b
  have hBridge3 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge10 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9307002030754060863110797333131930255964352234073638916015625 : Int) * (210347135841638265625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1957701220441427639503184102344204116029951284506539051120723819792270660400390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05AtanP3 * (q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (1957701220441427639503184102344204116029951284506539051120723819792270660400390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1957701220441427639503184102344204116029951284506539051120723819792270660400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1957701220441427639503184102344204116029951284506539051120723819792270660400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P05AtanP3 * (q11EdgeS000G011082P05AtanDown ^ 2)) = q11EdgeS000G011082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05AtanDown ^ 2) 3 q11EdgeS000G011082P05AtanP3 q11EdgeS000G011082P05AtanP4 q11EdgeS000G011082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_630b66a8c77d82d3 : q11EdgeS000G011082P05AtanP5 = N3.frac (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanP5_exact : (q11EdgeS000G011082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P05AtanP5 = N3.frac (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_630b66a8c77d82d3
  have hBridge2 : q11EdgeS000G011082P05AtanP4 = N3.frac (1957701220441427639503184102344204116029951284506539051120723819792270660400390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d0025bf5562b6c6
  have hBridge3 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge10 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1957701220441427639503184102344204116029951284506539051120723819792270660400390625 : Int) * (210347135841638265625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05AtanP4 * (q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P05AtanP4 * (q11EdgeS000G011082P05AtanDown ^ 2)) = q11EdgeS000G011082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05AtanDown ^ 2) 4 q11EdgeS000G011082P05AtanP4 q11EdgeS000G011082P05AtanP5 q11EdgeS000G011082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1c45fde0d7aa739 : q11EdgeS000G011082P05AtanP6 = N3.frac (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanP6_exact : (q11EdgeS000G011082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P05AtanP6 = N3.frac (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d1c45fde0d7aa739
  have hBridge2 : q11EdgeS000G011082P05AtanP5 = N3.frac (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_630b66a8c77d82d3
  have hBridge3 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14503349125 : Int) * (14503349125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (210347135841638265625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P05AtanDown ^ 2) = (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanDown) := pow_two q11EdgeS000G011082P05AtanDown
  have hBridge10 : (q11EdgeS000G011082P05AtanDown ^ 2) = N3.frac (210347135841638265625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (411796844553533999063576554716047724224156275871954837814187255576139636744371847249567508697509765625 : Int) * (210347135841638265625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P05AtanP5 * (q11EdgeS000G011082P05AtanDown ^ 2)) = N3.frac (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P05AtanP5 * (q11EdgeS000G011082P05AtanDown ^ 2)) = q11EdgeS000G011082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P05AtanDown ^ 2) 5 q11EdgeS000G011082P05AtanP5 q11EdgeS000G011082P05AtanP6 q11EdgeS000G011082P05AtanP5_exact hBridge19
def q11EdgeS000G011082P05AtanSeries : QI := ⟨((407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Rat) / (9009 * 2 ^ 520)), ((407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G011082P05AtanShifted : QI := ⟨((407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Rat) / (9009 * 2 ^ 520)), ((407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G011082P05AtanPositive : QI := ⟨((4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G011082P05AtanValue : QI := ⟨((1712606318135 : Rat) / 1099511627776), ((1712606318137 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2f2799d53a148462 : q11EdgeS000G011082P05AtanSeries.lo = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db7c888c1858352e : q11EdgeS000G011082P05AtanSeries.hi = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanSeries_exact : atser q11EdgeS000G011082P05AtanRatio = q11EdgeS000G011082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P05AtanRatio q11EdgeS000G011082P05AtanDown q11EdgeS000G011082P05AtanUp q11EdgeS000G011082P05AtanH0 q11EdgeS000G011082P05AtanP6 q11EdgeS000G011082P05AtanSeries
    q11EdgeS000G011082P05AtanDown_exact q11EdgeS000G011082P05AtanUp_exact q11EdgeS000G011082P05AtanH0_exact q11EdgeS000G011082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P05AtanDown = N3.frac (14503349125) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P05AtanUp = N3.frac (7251674563) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082P05AtanH0 = N3.frac (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3fd228e8a1bb41a
  have hBridge7 : q11EdgeS000G011082P05AtanP6 = N3.frac (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d1c45fde0d7aa739
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14503349125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14503349125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (14503349125 : Int) * (1789395388335591486047375703722657626790542856140446186968805135803578511302792587097096314279009135447422747052853201675193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (25952226039696035985522656121132265734187196290879541082883606368652336573772159478131158119739192150458385181974094811269358930756125 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanH0) = N3.frac (25952226039696035985522656121132265734187196290879541082883606368652336573772159478131158119739192150458385181974094811269358930756125) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14503349125 : Int) * (86620286800460212868000093574030322934448691392682513737435055840214474751200119445954798442812185385264456272125244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1256284260774703677896422897636830806854803860667456967016629196864500742195152845066384010785111471446713039767928421497344970703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanP6) = N3.frac (1256284260774703677896422897636830806854803860667456967016629196864500742195152845066384010785111471446713039767928421497344970703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1256284260774703677896422897636830806854803860667456967016629196864500742195152845066384010785111471446713039767928421497344970703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1256284260774703677896422897636830806854803860667456967016629196864500742195152845066384010785111471446713039767928421497344970703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanP6) / (13 : Rat)) = N3.frac (1256284260774703677896422897636830806854803860667456967016629196864500742195152845066384010785111471446713039767928421497344970703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((25952226039696035985522656121132265734187196290879541082883606368652336573772159478131158119739192150458385181974094811269358930756125 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1256284260774703677896422897636830806854803860667456967016629196864500742195152845066384010785111471446713039767928421497344970703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanH0) - ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanP6) / (13 : Rat))) = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((25952226039696035985522656121132265734187196290879541082883606368652336573772159478131158119739192150458385181974094811269358930756125 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1256284260774703677896422897636830806854803860667456967016629196864500742195152845066384010785111471446713039767928421497344970703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (407866109766227477136434274931468057125701589044849936727027826384071362706203649660972688445510971936064939196050971870281511414418458869304417174257732529625 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanH0) + ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanP6) / (13 : Rat))) = N3.frac (407866109766227477136434274931468057125701589044849936727027826384071362706203649660972688445510971936064939196050971870281511414418458869304417174257732529625) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7251674563 : Int) * 1099511627776 - (14503349125 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082P05AtanUp - q11EdgeS000G011082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((407866109766227477136434274931468057125701589044849936727027826384071362706203649660972688445510971936064939196050971870281511414418458869304417174257732529625 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanH0) + ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P05AtanUp - q11EdgeS000G011082P05AtanDown)) = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P05AtanSeries.lo = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f2799d53a148462
  have hBridge52 : q11EdgeS000G011082P05AtanSeries.hi = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db7c888c1858352e
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanH0) - ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanP6) / (13 : Rat))) = q11EdgeS000G011082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanH0) + ((q11EdgeS000G011082P05AtanDown * q11EdgeS000G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P05AtanUp - q11EdgeS000G011082P05AtanDown)) = q11EdgeS000G011082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0492454157a9fc45 : q11EdgeS000G011082P05AtanShifted.lo = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_adad6f44f42d8eec : q11EdgeS000G011082P05AtanShifted.hi = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanShifted_exact : atanS q11EdgeS000G011082P05AtanReduced = q11EdgeS000G011082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P05AtanReduced q11EdgeS000G011082P05AtanRatio q11EdgeS000G011082P05AtanIndex q11EdgeS000G011082P05AtanSeries q11EdgeS000G011082P05AtanShifted
    q11EdgeS000G011082P05AtanIndex_exact q11EdgeS000G011082P05AtanRatio_exact q11EdgeS000G011082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P05AtanSeries.lo = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f2799d53a148462
  have hBridge5 : q11EdgeS000G011082P05AtanSeries.hi = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db7c888c1858352e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P05AtanSeries.lo) = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P05AtanSeries.hi) = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P05AtanShifted.lo = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0492454157a9fc45
  have hBridge17 : q11EdgeS000G011082P05AtanShifted.hi = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adad6f44f42d8eec
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P05AtanSeries.lo) = q11EdgeS000G011082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P05AtanSeries.hi) = q11EdgeS000G011082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_540e5c1cb70d5961 : q11EdgeS000G011082P05AtanPositive.lo = N3.frac (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c59aba8f1d4c9eb6 : q11EdgeS000G011082P05AtanPositive.hi = N3.frac (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P05AtanPositive_exact : atanP q11EdgeS000G011082P05AtanMagnitude = q11EdgeS000G011082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P05AtanMagnitude q11EdgeS000G011082P05AtanReduced q11EdgeS000G011082P05AtanShifted q11EdgeS000G011082P05AtanPositive
    q11EdgeS000G011082P05AtanReduced_exact q11EdgeS000G011082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P05AtanMagnitude = N3.frac (957075147534306342197) (12624509512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt7 : (1 : Int) * 12624509512500000000 < (957075147534306342197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944450638021806342196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P05AtanShifted.lo = N3.frac (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0492454157a9fc45
  have hBridge24 : q11EdgeS000G011082P05AtanShifted.hi = N3.frac (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adad6f44f42d8eec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (407866109794351309826231048943984866568908224293339057394296551482161507755468623655999956917174809618563938364229852692754263680083549682199125336582100725209 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P05AtanShifted.hi) = N3.frac (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (407866109766227477136432533721482623386404024602713812079529525625920477610847364612905834247482289454221677187812023705782086270145340520512221854128337998375 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P05AtanShifted.lo) = N3.frac (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P05AtanPositive.lo = N3.frac (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_540e5c1cb70d5961
  have hBridge46 : q11EdgeS000G011082P05AtanPositive.hi = N3.frac (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c59aba8f1d4c9eb6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P05AtanShifted.hi) = q11EdgeS000G011082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P05AtanShifted.lo) = q11EdgeS000G011082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P05AtanValue_exact : atanI q11EdgeS000G011082P05AtanArgument = q11EdgeS000G011082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P05AtanArgument q11EdgeS000G011082P05AtanMagnitude q11EdgeS000G011082P05AtanPositive q11EdgeS000G011082P05AtanValue
    q11EdgeS000G011082P05AtanMagnitude_exact q11EdgeS000G011082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P05AtanArgument = N3.frac (957075147534306342197) (12624509512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt7 : (0 : Int) * 12624509512500000000 ≤ (957075147534306342197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957075147534306342197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P05AtanPositive.lo = N3.frac (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_540e5c1cb70d5961
  have hBridge10 : q11EdgeS000G011082P05AtanPositive.hi = N3.frac (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c59aba8f1d4c9eb6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712606318135 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1303382577211153275281867513339774787628867566441793827811948047852084693100878119793564905810176475481918500522028109157284588953925084429038963848504817600112748749737951232 rfl
  have hInt13 : (4593377452347758936677974706165427326028591695815050944073980515524289217221954995776695558883050856526033720076639152522644687269184544912815033366767328893202656401263186807 : Int) * 1099511627776 < ((1712606318135 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1645615021442480935413015084532209288603105252838403241033549145665722244080093186700773120366230579695315313208490758814919237468263066172704706656764020799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P05AtanPositive.lo) = N3.frac (1712606318135) 1099511627776 := root129_rdn_cert (1712606318135 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712606318137 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1303382593423621604397898615297599647173804696902152184902617075868798669621070996256550971499999522281015924401298024724373421190230891986618222207815902905878453218101428223 rfl
  have hInt17 : (4593377452350441034384236428779982103220534298014408541811361295019883110867022979623607992413645322601766200190928954997758397060678231282408461354550511117200029844121562249 : Int) * 1099511627776 ≤ (1712606318137 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1645615005230012606296983982574384429058168122378044883942880117649008267559900310237787054676407532896217889329220843247830405231957258615125448297452935494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G011082P05AtanPositive.hi) = N3.frac (1712606318137) 1099511627776 := root129_rup_cert (1712606318137 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P05AtanValue.lo = N3.frac (1712606318135) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G011082P05AtanValue.hi = N3.frac (1712606318137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712606318135 : Int) * 1099511627776 = (1712606318135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P05AtanPositive.lo) = q11EdgeS000G011082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712606318137 : Int) * 1099511627776 = (1712606318137 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P05AtanPositive.hi) = q11EdgeS000G011082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P05 : EV := ⟨⟨((-232886437785 : Rat) / 274877906944), ((-931545751137 : Rat) / 1099511627776)⟩, ⟨((468545282963 : Rat) / 1099511627776), ((117136320741 : Rat) / 274877906944)⟩, ⟨((1712606318135 : Rat) / 1099511627776), ((1712606318137 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G011082P05AtU_exact : edge q11EdgeS000G011082P05U q11EdgeS000G011082Y = q11EdgeS000G011082P05 := by
  refine q11Edge082_exact q11EdgeS000G011082P05U q11EdgeS000G011082Y q11EdgeS000G011082P05LogArgument q11EdgeS000G011082P05AtanArgument q11EdgeS000G011082P05LogValue q11EdgeS000G011082P05AtanValue q11EdgeS000G011082P05
    q11EdgeS000G011082P05LogArgument_exact q11EdgeS000G011082P05AtanArgument_exact q11EdgeS000G011082P05LogValue_exact q11EdgeS000G011082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P05U = N3.frac (957075147534306342197) (625048627063688702500) := rfl
  have hBridge5 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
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
  have hInt17 : 0 < (625048627063688702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625048627063688702499 rfl
  have hInt18 : (0 : Int) * 625048627063688702500 ≤ (957075147534306342197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957075147534306342197 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P05LogValue.lo = N3.frac (468545282963) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G011082P05LogValue.hi = N3.frac (117136320741) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468545282963 : Int) * (1099511627776 : Int) = (468545282963 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.lo) = N3.frac (468545282963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (117136320741 : Int) * (274877906944 : Int) = (117136320741 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.hi) = N3.frac (117136320741) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P05AtanValue.lo = N3.frac (1712606318135) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G011082P05AtanValue.hi = N3.frac (1712606318137) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468545282963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630966344813 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.lo) - (1 : Rat)) = N3.frac (-630966344813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (957075147534306342197 : Int) * (-630966344813 : Int) * (687248233381950332508716400640000 : Int) = (-603882207551083982257445073974161 : Int) * 625048627063688702500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.lo) - (1 : Rat))) = N3.frac (-603882207551083982257445073974161) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (1712606318135 : Int) * (4295301458637189578179477504 : Int) = (135130092215393179744921875 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.lo) = N3.frac (135130092215393179744921875) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-603882207551083982257445073974161 : Int) * 4295301458637189578179477504 + (135130092215393179744921875 : Int) * 687248233381950332508716400640000) * (687248233381950332508716400640000 : Int) = (-582261392796621073498257573974161 : Int) * 687248233381950332508716400640000 * 4295301458637189578179477504 := rfl
  have hBridge57 : ((q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.lo)) = N3.frac (-582261392796621073498257573974161) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((117136320741 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157741586203 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157741586203) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171812058345487583127179100160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (957075147534306342197 : Int) * (-157741586203 : Int) * (171812058345487583127179100160000 : Int) = (-150970551887531726777477691907991 : Int) * 625048627063688702500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.hi) - (1 : Rat))) = N3.frac (-150970551887531726777477691907991) (171812058345487583127179100160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (1712606318137 : Int) * (4295301458637189578179477504 : Int) = (135130092215550986113828125 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.hi) = N3.frac (135130092215550986113828125) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171812058345487583127179100160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171812058345487583127179100160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-150970551887531726777477691907991 : Int) * 4295301458637189578179477504 + (135130092215550986113828125 : Int) * 171812058345487583127179100160000) * (171812058345487583127179100160000 : Int) = (-145565348198909687332924566907991 : Int) * 171812058345487583127179100160000 * 4295301458637189578179477504 := rfl
  have hBridge77 : ((q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.hi)) = N3.frac (-145565348198909687332924566907991) (171812058345487583127179100160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687248233381950332508716400640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-931545751140 : Int) * 687248233381950332508716400640000 ≤ (-582261392796621073498257573974161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493187580271260171375482255704064 rfl
  have hInt80 : (-582261392796621073498257573974161 : Int) * 1099511627776 < ((-931545751140 : Int)+1) * 687248233381950332508716400640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194060653110690161133234144935935 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.lo))) = N3.frac (-931545751140) 1099511627776 := root129_rdn_cert (-931545751140 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171812058345487583127179100160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-931545751137 : Int)-1) * 171812058345487583127179100160000 < (-145565348198909687332924566907991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49691989221171241977128350121983 rfl
  have hInt84 : (-145565348198909687332924566907991 : Int) * 1099511627776 ≤ (-931545751137 : Int) * 171812058345487583127179100160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122120069124316341150050750038016 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.hi))) = N3.frac (-931545751137) 1099511627776 := root129_rup_cert (-931545751137 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P05.g.lo = N3.frac (-232886437785) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-931545751140 : Int) * 274877906944 = (-232886437785 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.lo))) = q11EdgeS000G011082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P05.g.hi = N3.frac (-931545751137) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-931545751137 : Int) * 1099511627776 = (-931545751137 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P05AtanValue.hi))) = q11EdgeS000G011082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P05.l.lo = N3.frac (468545282963) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468545282963 : Int) * 1099511627776 = (468545282963 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.lo) = q11EdgeS000G011082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P05.l.hi = N3.frac (117136320741) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (117136320741 : Int) * 274877906944 = (117136320741 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P05LogValue.hi) = q11EdgeS000G011082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P05.a.lo = N3.frac (1712606318135) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712606318135 : Int) * 1099511627776 = (1712606318135 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G011082P05AtanValue.lo = q11EdgeS000G011082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P05.a.hi = N3.frac (1712606318137) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712606318137 : Int) * 1099511627776 = (1712606318137 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G011082P05AtanValue.hi = q11EdgeS000G011082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P05_exact : edge (q11EdgeS000G011082X - pinnedEdge 5) q11EdgeS000G011082Y = q11EdgeS000G011082P05 := by
  rw [q11EdgeS000G011082P05U_exact]
  exact q11EdgeS000G011082P05AtU_exact

end Li2Lean.P0.Q11Data
end
