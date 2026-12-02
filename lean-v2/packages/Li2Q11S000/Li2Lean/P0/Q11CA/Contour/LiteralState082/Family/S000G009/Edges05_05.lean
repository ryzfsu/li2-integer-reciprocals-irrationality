/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G009.Coordinates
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
def q11EdgeS000G009082P05U : Rat := ((957090980252716696757 : Rat) / 625033183522515902500)
def q11EdgeS000G009082P05LogArgument : Rat := ((916131905550122169674561882539769494317049 : Rat) / 390666480504291044688408183365389506250000)
def q11EdgeS000G009082P05AtanArgument : Rat := ((50373209486985089303 : Rat) / 548887237500000000)
theorem q11EdgeS000G009082P05U_exact : q11EdgeS000G009082X - pinnedEdge 5 = q11EdgeS000G009082P05U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (28 : Int) * 1250066367045031805000) * (625033183522515902500 : Int) = (957090980252716696757 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 5) = N3.frac (957090980252716696757) (625033183522515902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P05U = N3.frac (957090980252716696757) (625033183522515902500) := rfl
  have hInt9 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (957090980252716696757 : Int) * 625033183522515902500 = (957090980252716696757 : Int) * 625033183522515902500 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 5) = q11EdgeS000G009082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P05LogArgument_exact : q11EdgeS000G009082P05U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P05LogArgument := by
  have hBridge1 : q11EdgeS000G009082P05U = N3.frac (957090980252716696757) (625033183522515902500) := rfl
  have hInt2 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957090980252716696757 : Int) * (957090980252716696757 : Int) * (390666480504291044688408183365389506250000 : Int) = (916023144481106141986905632539769494317049 : Int) * 625033183522515902500 * 625033183522515902500 := rfl
  have hBridge6 : (q11EdgeS000G009082P05U * q11EdgeS000G009082P05U) = N3.frac (916023144481106141986905632539769494317049) (390666480504291044688408183365389506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05U ^ 2) = (q11EdgeS000G009082P05U * q11EdgeS000G009082P05U) := pow_two q11EdgeS000G009082P05U
  have hBridge8 : (q11EdgeS000G009082P05U ^ 2) = N3.frac (916023144481106141986905632539769494317049) (390666480504291044688408183365389506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt10 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171543005000000 : Int) * (4171543005000000 : Int) * (62506636880686567150145309338462321 : Int) = (17401771042564430025000000000000 : Int) * 250013273409006361 * 250013273409006361 := rfl
  have hBridge14 : (q11EdgeS000G009082Y * q11EdgeS000G009082Y) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G009082Y ^ 2) = (q11EdgeS000G009082Y * q11EdgeS000G009082Y) := pow_two q11EdgeS000G009082Y
  have hBridge16 : (q11EdgeS000G009082Y ^ 2) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := hBridge15.trans hBridge14
  have hInt17 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((916023144481106141986905632539769494317049 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 390666480504291044688408183365389506250000) * (390666480504291044688408183365389506250000 : Int) = (916131905550122169674561882539769494317049 : Int) * 390666480504291044688408183365389506250000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P05U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (916131905550122169674561882539769494317049) (390666480504291044688408183365389506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P05LogArgument = N3.frac (916131905550122169674561882539769494317049) (390666480504291044688408183365389506250000) := rfl
  have hInt23 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916131905550122169674561882539769494317049 : Int) * 390666480504291044688408183365389506250000 = (916131905550122169674561882539769494317049 : Int) * 390666480504291044688408183365389506250000 := rfl
  have hBridge26 : ((q11EdgeS000G009082P05U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P05AtanArgument_exact : q11EdgeS000G009082P05U / q11EdgeS000G009082Y = q11EdgeS000G009082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P05U = N3.frac (957090980252716696757) (625033183522515902500) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (548887237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (957090980252716696757 : Int) * 250013273409006361 * (548887237500000000 : Int) = (50373209486985089303 : Int) * 625033183522515902500 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P05U / q11EdgeS000G009082Y) = N3.frac (50373209486985089303) (548887237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P05AtanArgument = N3.frac (50373209486985089303) (548887237500000000) := rfl
  have hInt10 : (548887237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (548887237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50373209486985089303 : Int) * 548887237500000000 = (50373209486985089303 : Int) * 548887237500000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P05U / q11EdgeS000G009082Y) = q11EdgeS000G009082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P05LogK : Int := 1
def q11EdgeS000G009082P05LogDown : Rat := ((322301033297 : Rat) / 274877906944)
def q11EdgeS000G009082P05LogUp : Rat := ((1289204133189 : Rat) / 1099511627776)
def q11EdgeS000G009082P05LogY : Rat := ((47423126353 : Rat) / 597178940241)
theorem q11EdgeS000G009082P05LogK_exact : logRed q11EdgeS000G009082P05LogArgument = q11EdgeS000G009082P05LogK := by
  have hBridge1 : q11EdgeS000G009082P05LogArgument = N3.frac (916131905550122169674561882539769494317049) (390666480504291044688408183365389506250000) := rfl
  have hInt2 : (390666480504291044688408183365389506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-92297407554352057531348614269599605144551 : Int) * 916131905550122169674561882539769494317049 + (216441911655576577398845664047559289533147 : Int) * 390666480504291044688408183365389506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P05LogArgument.num = (916131905550122169674561882539769494317049 : Int) ∧ q11EdgeS000G009082P05LogArgument.den = (390666480504291044688408183365389506250000 : Nat) := N3.canonical hInt2 (-92297407554352057531348614269599605144551) (216441911655576577398845664047559289533147) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916131905550122169674561882539769494317049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916131905550122169674561882539769494317049 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916131905550122169674561882539769494317049 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390666480504291044688408183365389506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390666480504291044688408183365389506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390666480504291044688408183365389506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781332961008582089376816366730779012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916131905550122169674561882539769494317049 : Int) * 1 * (781332961008582089376816366730779012500000 : Int) = (916131905550122169674561882539769494317049 : Int) * 390666480504291044688408183365389506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P05LogArgument / pow2z (1 : Int)) = N3.frac (916131905550122169674561882539769494317049) (781332961008582089376816366730779012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781332961008582089376816366730779012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781332961008582089376816366730779012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916131905550122169674561882539769494317049 : Int) * 3 ≤ (4 : Int) * 781332961008582089376816366730779012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376936127383961848483579819303807567048853 rfl
  have hBridge42 : (q11EdgeS000G009082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781332961008582089376816366730779012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781332961008582089376816366730779012499999 rfl
  have hInt45 : (2 : Int) * 781332961008582089376816366730779012500000 ≤ (916131905550122169674561882539769494317049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185729794633202330270052914157750457951147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916131905550122169674561882539769494317049 : Int) - (Nat.log2 390666480504291044688408183365389506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G009082P05LogDown_exact : rdn (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK) = q11EdgeS000G009082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogArgument = N3.frac (916131905550122169674561882539769494317049) (390666480504291044688408183365389506250000) := rfl
  have hInt10 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781332961008582089376816366730779012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916131905550122169674561882539769494317049 : Int) * 1 * (781332961008582089376816366730779012500000 : Int) = (916131905550122169674561882539769494317049 : Int) * 390666480504291044688408183365389506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK) = N3.frac (916131905550122169674561882539769494317049) (781332961008582089376816366730779012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781332961008582089376816366730779012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289204133188 : Int) * 781332961008582089376816366730779012500000 ≤ (916131905550122169674561882539769494317049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661040770561912476739391582321810568753024 rfl
  have hInt18 : (916131905550122169674561882539769494317049 : Int) * 1099511627776 < ((1289204133188 : Int)+1) * 781332961008582089376816366730779012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120292190446669612637424784408968443746975 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK)) = N3.frac (1289204133188) 1099511627776 := root129_rdn_cert (1289204133188 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P05LogDown = N3.frac (322301033297) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289204133188 : Int) * 274877906944 = (322301033297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK)) = q11EdgeS000G009082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P05LogUp_exact : rup (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK) = q11EdgeS000G009082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogArgument = N3.frac (916131905550122169674561882539769494317049) (390666480504291044688408183365389506250000) := rfl
  have hInt10 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781332961008582089376816366730779012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916131905550122169674561882539769494317049 : Int) * 1 * (781332961008582089376816366730779012500000 : Int) = (916131905550122169674561882539769494317049 : Int) * 390666480504291044688408183365389506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK) = N3.frac (916131905550122169674561882539769494317049) (781332961008582089376816366730779012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781332961008582089376816366730779012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289204133189 : Int)-1) * 781332961008582089376816366730779012500000 < (916131905550122169674561882539769494317049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661040770561912476739391582321810568753023 rfl
  have hInt18 : (916131905550122169674561882539769494317049 : Int) * 1099511627776 ≤ (1289204133189 : Int) * 781332961008582089376816366730779012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120292190446669612637424784408968443746976 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK)) = N3.frac (1289204133189) 1099511627776 := root129_rup_cert (1289204133189 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P05LogUp = N3.frac (1289204133189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289204133189 : Int) * 1099511627776 = (1289204133189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P05LogArgument / pow2z q11EdgeS000G009082P05LogK)) = q11EdgeS000G009082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P05LogY_exact : logCoordinate q11EdgeS000G009082P05LogDown = q11EdgeS000G009082P05LogY := by
  have hBridge1 : q11EdgeS000G009082P05LogDown = N3.frac (322301033297) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((322301033297 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (47423126353 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P05LogDown - (1 : Rat)) = N3.frac (47423126353) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((322301033297 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (597178940241 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P05LogDown + (1 : Rat)) = N3.frac (597178940241) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47423126353 : Int) * 274877906944 * (597178940241 : Int) = (47423126353 : Int) * 274877906944 * (597178940241 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P05LogDown - (1 : Rat)) / (q11EdgeS000G009082P05LogDown + (1 : Rat))) = N3.frac (47423126353) (597178940241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P05LogDown = ((q11EdgeS000G009082P05LogDown - (1 : Rat)) / (q11EdgeS000G009082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P05LogDown = N3.frac (47423126353) (597178940241) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt23 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47423126353 : Int) * 597178940241 = (47423126353 : Int) * 597178940241 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P05LogDown = q11EdgeS000G009082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P05LogH0 : Rat := ((741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044 : Rat) / 740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795)
def q11EdgeS000G009082P05LogH1 : Rat := ((694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961 : Rat) / 2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195)
def q11EdgeS000G009082P05LogH2 : Rat := ((1169385882502756732351329011159375851224635349887523442995602429352486944 : Rat) / 5820581535843577776075669957838228808834540073712881890025354532059131595)
def q11EdgeS000G009082P05LogH3 : Rat := ((468624781191601288475239444533251119501219184125 : Rat) / 3264280009910118514269235546586534964689511972399)
def q11EdgeS000G009082P05LogH4 : Rat := ((146040375168845769194236 : Rat) / 1307616517780334113506297)
def q11EdgeS000G009082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P05LogP1 : Rat := ((2248952913092603080609 : Rat) / 356622686667363849138081)
def q11EdgeS000G009082P05LogP2 : Rat := ((5057789205307705504785344058572276951810881 : Rat) / 127179740645848773283216969347527336286604362561)
def q11EdgeS000G009082P05LogP3 : Rat := ((11374729767085086217815574463741835122915609230067568821766306529 : Rat) / 45355180798781125527862363307830354354554857717243235506691074275785441)
def q11EdgeS000G009082P05LogP4 : Rat := ((25581231645327151185939460720990703553608299536783087673175604375764149414265189996161 : Rat) / 16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721)
def q11EdgeS000G009082P05LogP5 : Rat := ((57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049 : Rat) / 5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401)
def q11EdgeS000G009082P05LogP6 : Rat := ((129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841 : Rat) / 2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481)
theorem q11EdgeS000G009082P05LogH6_exact : hsum (q11EdgeS000G009082P05LogY ^ 2) 6 0 = q11EdgeS000G009082P05LogH6 := by
  have hBridge1 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt2 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge6 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge8 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P05LogH5_exact : hsum (q11EdgeS000G009082P05LogY ^ 2) 5 1 = q11EdgeS000G009082P05LogH5 := by
  have hBridge1 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt2 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge6 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge8 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2248952913092603080609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 356622686667363849138081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH6)) = q11EdgeS000G009082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 5 0 q11EdgeS000G009082P05LogH6 q11EdgeS000G009082P05LogH5 q11EdgeS000G009082P05LogH6_exact hBridge32
theorem q11EdgeS000G009082P05LogH4_exact : hsum (q11EdgeS000G009082P05LogY ^ 2) 4 2 = q11EdgeS000G009082P05LogH4 := by
  have hBridge1 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt2 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge6 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge8 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogH4 = N3.frac (146040375168845769194236) (1307616517780334113506297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3922849553341002340518891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2248952913092603080609 : Int) * (1 : Int) * (3922849553341002340518891 : Int) = (2248952913092603080609 : Int) * 356622686667363849138081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH5) = N3.frac (2248952913092603080609) (3922849553341002340518891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3922849553341002340518891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1307616517780334113506297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3922849553341002340518891 + (2248952913092603080609 : Int) * 9) * (1307616517780334113506297 : Int) = (146040375168845769194236 : Int) * 9 * 3922849553341002340518891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH5)) = N3.frac (146040375168845769194236) (1307616517780334113506297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1307616517780334113506297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1307616517780334113506297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146040375168845769194236 : Int) * 1307616517780334113506297 = (146040375168845769194236 : Int) * 1307616517780334113506297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH5)) = q11EdgeS000G009082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 4 1 q11EdgeS000G009082P05LogH5 q11EdgeS000G009082P05LogH4 q11EdgeS000G009082P05LogH5_exact hBridge32
theorem q11EdgeS000G009082P05LogH3_exact : hsum (q11EdgeS000G009082P05LogY ^ 2) 3 3 = q11EdgeS000G009082P05LogH3 := by
  have hBridge1 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt2 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge6 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge8 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogH3 = N3.frac (468624781191601288475239444533251119501219184125) (3264280009910118514269235546586534964689511972399) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P05LogH4 = N3.frac (146040375168845769194236) (1307616517780334113506297) := rfl
  have hInt19 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1307616517780334113506297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (466325715701445502038462220940933566384215996057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2248952913092603080609 : Int) * (146040375168845769194236 : Int) * (466325715701445502038462220940933566384215996057 : Int) = (328437927165112348111031941759650445286169724 : Int) * 356622686667363849138081 * 1307616517780334113506297 := rfl
  have hBridge23 : ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH4) = N3.frac (328437927165112348111031941759650445286169724) (466325715701445502038462220940933566384215996057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466325715701445502038462220940933566384215996057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3264280009910118514269235546586534964689511972399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 466325715701445502038462220940933566384215996057 + (328437927165112348111031941759650445286169724 : Int) * 7) * (3264280009910118514269235546586534964689511972399 : Int) = (468624781191601288475239444533251119501219184125 : Int) * 7 * 466325715701445502038462220940933566384215996057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH4)) = N3.frac (468624781191601288475239444533251119501219184125) (3264280009910118514269235546586534964689511972399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3264280009910118514269235546586534964689511972399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3264280009910118514269235546586534964689511972399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468624781191601288475239444533251119501219184125 : Int) * 3264280009910118514269235546586534964689511972399 = (468624781191601288475239444533251119501219184125 : Int) * 3264280009910118514269235546586534964689511972399 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH4)) = q11EdgeS000G009082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 3 2 q11EdgeS000G009082P05LogH4 q11EdgeS000G009082P05LogH3 q11EdgeS000G009082P05LogH4_exact hBridge32
theorem q11EdgeS000G009082P05LogH2_exact : hsum (q11EdgeS000G009082P05LogY ^ 2) 2 4 = q11EdgeS000G009082P05LogH2 := by
  have hBridge1 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt2 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge6 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge8 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogH2 = N3.frac (1169385882502756732351329011159375851224635349887523442995602429352486944) (5820581535843577776075669957838228808834540073712881890025354532059131595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P05LogH3 = N3.frac (468624781191601288475239444533251119501219184125) (3264280009910118514269235546586534964689511972399) := rfl
  have hInt19 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3264280009910118514269235546586534964689511972399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1164116307168715555215133991567645761766908014742576378005070906411826319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2248952913092603080609 : Int) * (468624781191601288475239444533251119501219184125 : Int) * (1164116307168715555215133991567645761766908014742576378005070906411826319 : Int) = (1053915066808235427239003918346017891545467028989412998106304588132125 : Int) * 356622686667363849138081 * 3264280009910118514269235546586534964689511972399 := rfl
  have hBridge23 : ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH3) = N3.frac (1053915066808235427239003918346017891545467028989412998106304588132125) (1164116307168715555215133991567645761766908014742576378005070906411826319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1164116307168715555215133991567645761766908014742576378005070906411826319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5820581535843577776075669957838228808834540073712881890025354532059131595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1164116307168715555215133991567645761766908014742576378005070906411826319 + (1053915066808235427239003918346017891545467028989412998106304588132125 : Int) * 5) * (5820581535843577776075669957838228808834540073712881890025354532059131595 : Int) = (1169385882502756732351329011159375851224635349887523442995602429352486944 : Int) * 5 * 1164116307168715555215133991567645761766908014742576378005070906411826319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH3)) = N3.frac (1169385882502756732351329011159375851224635349887523442995602429352486944) (5820581535843577776075669957838228808834540073712881890025354532059131595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5820581535843577776075669957838228808834540073712881890025354532059131595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5820581535843577776075669957838228808834540073712881890025354532059131595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1169385882502756732351329011159375851224635349887523442995602429352486944 : Int) * 5820581535843577776075669957838228808834540073712881890025354532059131595 = (1169385882502756732351329011159375851224635349887523442995602429352486944 : Int) * 5820581535843577776075669957838228808834540073712881890025354532059131595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH3)) = q11EdgeS000G009082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 2 3 q11EdgeS000G009082P05LogH3 q11EdgeS000G009082P05LogH2 q11EdgeS000G009082P05LogH3_exact hBridge32
theorem q11EdgeS000G009082P05LogH1_exact : hsum (q11EdgeS000G009082P05LogY ^ 2) 1 5 = q11EdgeS000G009082P05LogH1 := by
  have hBridge1 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt2 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge6 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge8 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogH1 = N3.frac (694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961) (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P05LogH2 = N3.frac (1169385882502756732351329011159375851224635349887523442995602429352486944) (5820581535843577776075669957838228808834540073712881890025354532059131595) := rfl
  have hInt19 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5820581535843577776075669957838228808834540073712881890025354532059131595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2248952913092603080609 : Int) * (1169385882502756732351329011159375851224635349887523442995602429352486944 : Int) * (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) = (2629893786983939218892312103418935386402170229989402968153014782157251204701112448149852068896 : Int) * 356622686667363849138081 * 5820581535843577776075669957838228808834540073712881890025354532059131595 := rfl
  have hBridge23 : ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH2) = N3.frac (2629893786983939218892312103418935386402170229989402968153014782157251204701112448149852068896) (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 + (2629893786983939218892312103418935386402170229989402968153014782157251204701112448149852068896 : Int) * 3) * (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) = (694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961 : Int) * 3 * 2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH2)) = N3.frac (694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961) (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961 : Int) * 2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 = (694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961 : Int) * 2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH2)) = q11EdgeS000G009082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 1 4 q11EdgeS000G009082P05LogH2 q11EdgeS000G009082P05LogH1 q11EdgeS000G009082P05LogH2_exact hBridge32
theorem q11EdgeS000G009082P05LogH0_exact : hsum (q11EdgeS000G009082P05LogY ^ 2) 0 6 = q11EdgeS000G009082P05LogH0 := by
  have hBridge1 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt2 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge6 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge8 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P05LogH0 = N3.frac (741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044) (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P05LogH1 = N3.frac (694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961) (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195) := rfl
  have hInt19 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2248952913092603080609 : Int) * (694547035546646499331100713849189666221084467335619493738837430866578708737211481107471886991961 : Int) * (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) = (1562003578872462387171399596064700126522679568163895698447621900816477634762814564822928493699052998275710903017984249 : Int) * 356622686667363849138081 * 2075751425278987680336625205237312192504046891316890272312053248253264372597531105977966104769195 := rfl
  have hBridge23 : ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH1) = N3.frac (1562003578872462387171399596064700126522679568163895698447621900816477634762814564822928493699052998275710903017984249) (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 + (1562003578872462387171399596064700126522679568163895698447621900816477634762814564822928493699052998275710903017984249 : Int) * 1) * (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) = (741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044 : Int) * 1 * 740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH1)) = N3.frac (741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044) (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044 : Int) * 740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 = (741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044 : Int) * 740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P05LogY ^ 2) * q11EdgeS000G009082P05LogH1)) = q11EdgeS000G009082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 0 5 q11EdgeS000G009082P05LogH1 q11EdgeS000G009082P05LogH0 q11EdgeS000G009082P05LogH1_exact hBridge32
theorem q11EdgeS000G009082P05LogP0_exact : (q11EdgeS000G009082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P05LogP0 := by
  have hBridge1 : q11EdgeS000G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P05LogP1_exact : (q11EdgeS000G009082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P05LogP1 := by
  have hBridge1 : q11EdgeS000G009082P05LogP1 = N3.frac (2248952913092603080609) (356622686667363849138081) := rfl
  have hBridge2 : q11EdgeS000G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt4 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge8 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge10 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2248952913092603080609 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 1 * 356622686667363849138081 := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogP0 * (q11EdgeS000G009082P05LogY ^ 2)) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2248952913092603080609 : Int) * 356622686667363849138081 = (2248952913092603080609 : Int) * 356622686667363849138081 := rfl
  have hBridge19 : (q11EdgeS000G009082P05LogP0 * (q11EdgeS000G009082P05LogY ^ 2)) = q11EdgeS000G009082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 0 q11EdgeS000G009082P05LogP0 q11EdgeS000G009082P05LogP1 q11EdgeS000G009082P05LogP0_exact hBridge19
theorem q11EdgeS000G009082P05LogP2_exact : (q11EdgeS000G009082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P05LogP2 := by
  have hBridge1 : q11EdgeS000G009082P05LogP2 = N3.frac (5057789205307705504785344058572276951810881) (127179740645848773283216969347527336286604362561) := rfl
  have hBridge2 : q11EdgeS000G009082P05LogP1 = N3.frac (2248952913092603080609) (356622686667363849138081) := rfl
  have hBridge3 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt4 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge8 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge10 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge9.trans hBridge8
  have hInt11 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127179740645848773283216969347527336286604362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2248952913092603080609 : Int) * (2248952913092603080609 : Int) * (127179740645848773283216969347527336286604362561 : Int) = (5057789205307705504785344058572276951810881 : Int) * 356622686667363849138081 * 356622686667363849138081 := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogP1 * (q11EdgeS000G009082P05LogY ^ 2)) = N3.frac (5057789205307705504785344058572276951810881) (127179740645848773283216969347527336286604362561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127179740645848773283216969347527336286604362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127179740645848773283216969347527336286604362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5057789205307705504785344058572276951810881 : Int) * 127179740645848773283216969347527336286604362561 = (5057789205307705504785344058572276951810881 : Int) * 127179740645848773283216969347527336286604362561 := rfl
  have hBridge19 : (q11EdgeS000G009082P05LogP1 * (q11EdgeS000G009082P05LogY ^ 2)) = q11EdgeS000G009082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 1 q11EdgeS000G009082P05LogP1 q11EdgeS000G009082P05LogP2 q11EdgeS000G009082P05LogP1_exact hBridge19
theorem q11EdgeS000G009082P05LogP3_exact : (q11EdgeS000G009082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P05LogP3 := by
  have hBridge1 : q11EdgeS000G009082P05LogP3 = N3.frac (11374729767085086217815574463741835122915609230067568821766306529) (45355180798781125527862363307830354354554857717243235506691074275785441) := rfl
  have hBridge2 : q11EdgeS000G009082P05LogP2 = N3.frac (5057789205307705504785344058572276951810881) (127179740645848773283216969347527336286604362561) := rfl
  have hBridge3 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt4 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge8 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge10 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge9.trans hBridge8
  have hInt11 : (127179740645848773283216969347527336286604362561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45355180798781125527862363307830354354554857717243235506691074275785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5057789205307705504785344058572276951810881 : Int) * (2248952913092603080609 : Int) * (45355180798781125527862363307830354354554857717243235506691074275785441 : Int) = (11374729767085086217815574463741835122915609230067568821766306529 : Int) * 127179740645848773283216969347527336286604362561 * 356622686667363849138081 := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogP2 * (q11EdgeS000G009082P05LogY ^ 2)) = N3.frac (11374729767085086217815574463741835122915609230067568821766306529) (45355180798781125527862363307830354354554857717243235506691074275785441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45355180798781125527862363307830354354554857717243235506691074275785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45355180798781125527862363307830354354554857717243235506691074275785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11374729767085086217815574463741835122915609230067568821766306529 : Int) * 45355180798781125527862363307830354354554857717243235506691074275785441 = (11374729767085086217815574463741835122915609230067568821766306529 : Int) * 45355180798781125527862363307830354354554857717243235506691074275785441 := rfl
  have hBridge19 : (q11EdgeS000G009082P05LogP2 * (q11EdgeS000G009082P05LogY ^ 2)) = q11EdgeS000G009082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 2 q11EdgeS000G009082P05LogP2 q11EdgeS000G009082P05LogP3 q11EdgeS000G009082P05LogP2_exact hBridge19
theorem q11EdgeS000G009082P05LogP4_exact : (q11EdgeS000G009082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P05LogP4 := by
  have hBridge1 : q11EdgeS000G009082P05LogP4 = N3.frac (25581231645327151185939460720990703553608299536783087673175604375764149414265189996161) (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721) := rfl
  have hBridge2 : q11EdgeS000G009082P05LogP3 = N3.frac (11374729767085086217815574463741835122915609230067568821766306529) (45355180798781125527862363307830354354554857717243235506691074275785441) := rfl
  have hBridge3 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt4 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge8 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge10 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge9.trans hBridge8
  have hInt11 : (45355180798781125527862363307830354354554857717243235506691074275785441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11374729767085086217815574463741835122915609230067568821766306529 : Int) * (2248952913092603080609 : Int) * (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 : Int) = (25581231645327151185939460720990703553608299536783087673175604375764149414265189996161 : Int) * 45355180798781125527862363307830354354554857717243235506691074275785441 * 356622686667363849138081 := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogP3 * (q11EdgeS000G009082P05LogY ^ 2)) = N3.frac (25581231645327151185939460720990703553608299536783087673175604375764149414265189996161) (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25581231645327151185939460720990703553608299536783087673175604375764149414265189996161 : Int) * 16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 = (25581231645327151185939460720990703553608299536783087673175604375764149414265189996161 : Int) * 16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 := rfl
  have hBridge19 : (q11EdgeS000G009082P05LogP3 * (q11EdgeS000G009082P05LogY ^ 2)) = q11EdgeS000G009082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 3 q11EdgeS000G009082P05LogP3 q11EdgeS000G009082P05LogP4 q11EdgeS000G009082P05LogP3_exact hBridge19
theorem q11EdgeS000G009082P05LogP5_exact : (q11EdgeS000G009082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P05LogP5 := by
  have hBridge1 : q11EdgeS000G009082P05LogP5 = N3.frac (57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049) (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401) := rfl
  have hBridge2 : q11EdgeS000G009082P05LogP4 = N3.frac (25581231645327151185939460720990703553608299536783087673175604375764149414265189996161) (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721) := rfl
  have hBridge3 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt4 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge8 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge10 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge9.trans hBridge8
  have hInt11 : (16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25581231645327151185939460720990703553608299536783087673175604375764149414265189996161 : Int) * (2248952913092603080609 : Int) * (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 : Int) = (57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049 : Int) * 16174686430745358548077599001849185915615949802469274849184830505869592513746995630997138478721 * 356622686667363849138081 := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogP4 * (q11EdgeS000G009082P05LogY ^ 2)) = N3.frac (57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049) (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049 : Int) * 5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 = (57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049 : Int) * 5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 := rfl
  have hBridge19 : (q11EdgeS000G009082P05LogP4 * (q11EdgeS000G009082P05LogY ^ 2)) = q11EdgeS000G009082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 4 q11EdgeS000G009082P05LogP4 q11EdgeS000G009082P05LogP5 q11EdgeS000G009082P05LogP4_exact hBridge19
theorem q11EdgeS000G009082P05LogP6_exact : (q11EdgeS000G009082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P05LogP6 := by
  have hBridge1 : q11EdgeS000G009082P05LogP6 = N3.frac (129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841) (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481) := rfl
  have hBridge2 : q11EdgeS000G009082P05LogP5 = N3.frac (57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049) (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401) := rfl
  have hBridge3 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hInt4 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge8 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge10 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge9.trans hBridge8
  have hInt11 : (5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57530985429255180353739686709569004831346728283739287786538809049757325165200123450546259290710197483542049 : Int) * (2248952913092603080609 : Int) * (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 : Int) = (129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841 : Int) * 5768260130934563742472204789044243522370063140934149135569390097723595787237984439473224002974569811474967035409274401 * 356622686667363849138081 := rfl
  have hBridge15 : (q11EdgeS000G009082P05LogP5 * (q11EdgeS000G009082P05LogY ^ 2)) = N3.frac (129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841) (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841 : Int) * 2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 = (129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841 : Int) * 2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 := rfl
  have hBridge19 : (q11EdgeS000G009082P05LogP5 * (q11EdgeS000G009082P05LogY ^ 2)) = q11EdgeS000G009082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05LogY ^ 2) 5 q11EdgeS000G009082P05LogP5 q11EdgeS000G009082P05LogP6 q11EdgeS000G009082P05LogP5_exact hBridge19
def q11EdgeS000G009082P05LogPositive : QI := ⟨((937120523509 : Rat) / 1099511627776), ((937120523511 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P05LogPositive_exact : logPos q11EdgeS000G009082P05LogArgument q11EdgeS000G009082P05LogK = q11EdgeS000G009082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P05LogArgument q11EdgeS000G009082P05LogK q11EdgeS000G009082P05LogDown q11EdgeS000G009082P05LogUp q11EdgeS000G009082P05LogY q11EdgeS000G009082P05LogH0 q11EdgeS000G009082P05LogP6 q11EdgeS000G009082P05LogPositive
    q11EdgeS000G009082P05LogDown_exact q11EdgeS000G009082P05LogUp_exact q11EdgeS000G009082P05LogY_exact q11EdgeS000G009082P05LogH0_exact q11EdgeS000G009082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P05LogDown = N3.frac (322301033297) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082P05LogUp = N3.frac (1289204133189) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P05LogY = N3.frac (47423126353) (597178940241) := rfl
  have hBridge7 : q11EdgeS000G009082P05LogH0 = N3.frac (741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044) (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795) := rfl
  have hBridge8 : q11EdgeS000G009082P05LogP6 = N3.frac (129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841) (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (322301033297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322301033296 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (597178940241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597178940240 rfl
  have hInt15 : (0 : Int) * 597178940241 ≤ (47423126353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47423126353 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G009082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47423126353 : Int) * (741822053715474809337771014190075952164014115988046368096519351108677936996970817630553342208768845470896480447208199044 : Int) * (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 : Int) = (35179520984790914994613699061316927838140825202176720351863985287136404440990720462747451220872893063336255576430948369361185806532 : Int) * 597178940241 * 740260050136602346950599614594011252037491436419882472398071729207861459362208003065730413715069792472620769544190214795 := rfl
  have hBridge21 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0) = N3.frac (35179520984790914994613699061316927838140825202176720351863985287136404440990720462747451220872893063336255576430948369361185806532) (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35179520984790914994613699061316927838140825202176720351863985287136404440990720462747451220872893063336255576430948369361185806532 : Int) * (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 : Int) = (70359041969581829989227398122633855676281650404353440703727970574272808881981440925494902441745786126672511152861896738722371613064 : Int) * 1 * 442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) = N3.frac (70359041969581829989227398122633855676281650404353440703727970574272808881981440925494902441745786126672511152861896738722371613064) (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1228452274512544774546294550657068652428511365797162935503150098595396664094620381369853840631001977324359039337448001286763987135228003277376614913179921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47423126353 : Int) * (129384477274211539758103760802320787732936922812780073329369306290839600892906560136226872546603698943598212238965490314388027841 : Int) * (1228452274512544774546294550657068652428511365797162935503150098595396664094620381369853840631001977324359039337448001286763987135228003277376614913179921 : Int) = (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873 : Int) * 597178940241 * 2057092425290124095888871505662692357442816901167753943770557947248930444210956508806243773447029508313914967988982488232788663764877467564481 := rfl
  have hBridge31 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) = N3.frac (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873) (1228452274512544774546294550657068652428511365797162935503150098595396664094620381369853840631001977324359039337448001286763987135228003277376614913179921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (597178940241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47423126353 : Int) * (47423126353 : Int) * (356622686667363849138081 : Int) = (2248952913092603080609 : Int) * 597178940241 * 597178940241 := rfl
  have hBridge36 : (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) = N3.frac (2248952913092603080609) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G009082P05LogY ^ 2) = (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogY) := pow_two q11EdgeS000G009082P05LogY
  have hBridge38 : (q11EdgeS000G009082P05LogY ^ 2) = N3.frac (2248952913092603080609) (356622686667363849138081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 356622686667363849138081 - (2248952913092603080609 : Int) * 1) * (356622686667363849138081 : Int) = (354373733754271246057472 : Int) * 1 * 356622686667363849138081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2)) = N3.frac (354373733754271246057472) (356622686667363849138081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1228452274512544774546294550657068652428511365797162935503150098595396664094620381369853840631001977324359039337448001286763987135228003277376614913179921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356622686667363849138081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1220705343583450151421526839666227280766198533347763922658169769067789770131682988672042859839054859256907931736789139990490900018211962733224443145879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354373733754271246057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873 : Int) * 356622686667363849138081 * (1220705343583450151421526839666227280766198533347763922658169769067789770131682988672042859839054859256907931736789139990490900018211962733224443145879552 : Int) = (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873 : Int) * 1228452274512544774546294550657068652428511365797162935503150098595396664094620381369853840631001977324359039337448001286763987135228003277376614913179921 * (354373733754271246057472 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))) = N3.frac (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873) (1220705343583450151421526839666227280766198533347763922658169769067789770131682988672042859839054859256907931736789139990490900018211962733224443145879552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1220705343583450151421526839666227280766198533347763922658169769067789770131682988672042859839054859256907931736789139990490900018211962733224443145879552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873 : Int) * (610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 : Int) = (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873 : Int) * 1 * 1220705343583450151421526839666227280766198533347763922658169769067789770131682988672042859839054859256907931736789139990490900018211962733224443145879552 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2)))) = N3.frac (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873) (610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G009082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G009082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G009082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G009082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1289204133189 : Int) * 274877906944 - (322301033297 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G009082P05LogUp - q11EdgeS000G009082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289204133188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (322301033297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1289204133188 : Int) = (1 : Int) * 1099511627776 * (322301033297 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G009082P05LogUp - q11EdgeS000G009082P05LogDown) / q11EdgeS000G009082P05LogDown) = N3.frac (1) (1289204133188) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((70359041969581829989227398122633855676281650404353440703727970574272808881981440925494902441745786126672511152861896738722371613064 : Int) * 610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 - (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873 : Int) * 442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595) * (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) = (37400094609198919410771129745920027774421594256504916866001863908550765572094849301493381924071146097724203422378942452581404290708473251772800872089380207 : Int) * 442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 * 610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) = N3.frac (37400094609198919410771129745920027774421594256504916866001863908550765572094849301493381924071146097724203422378942452581404290708473251772800872089380207) (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G009082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((37400094609198919410771129745920027774421594256504916866001863908550765572094849301493381924071146097724203422378942452581404290708473251772800872089380207 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760) * (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 : Int) = (19100172476298286496358334286335269375767349483674920057931495593050456151128909961538924915198765036364755446199188388616585320186390020196216072297630566491022495560767 : Int) * 234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) + ((q11EdgeS000G009082P05LogK : Rat) * L2.lo)) = N3.frac (19100172476298286496358334286335269375767349483674920057931495593050456151128909961538924915198765036364755446199188388616585320186390020196216072297630566491022495560767) (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((70359041969581829989227398122633855676281650404353440703727970574272808881981440925494902441745786126672511152861896738722371613064 : Int) * 610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 + (6135816413891790878399237704212947372297560110329477580699285998030444159600399422762879869451614096019430639473371477185821138174224793873 : Int) * 442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595) * (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) = (37400094609203643989409826424896395187453838225981585987286817606287904022313332743496274231626673515223681165232877414173798786745906334049195025180662417 : Int) * 442067712243325716836392475822754676956978688001338245968451409140253032707871063036601767526967870400151470164285401089800259065595 * 610352671791725075710763419833113640383099266673881961329084884533894885065841494336021429919527429628453965868394569995245450009105981366612221572939776 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) = N3.frac (37400094609203643989409826424896395187453838225981585987286817606287904022313332743496274231626673515223681165232877414173798786745906334049195025180662417) (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289204133188 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((37400094609203643989409826424896395187453838225981585987286817606287904022313332743496274231626673515223681165232877414173798786745906334049195025180662417 : Int) * 1289204133188 + (1 : Int) * 234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760) * (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) = (37400094609385915960613278208712849165016641620877067740624552201872080276715492959750206187229261583304076858168373445962783639055436081747664597383649937 : Int) * 234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 * 1289204133188 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) + ((q11EdgeS000G009082P05LogUp - q11EdgeS000G009082P05LogDown) / q11EdgeS000G009082P05LogDown)) = N3.frac (37400094609385915960613278208712849165016641620877067740624552201872080276715492959750206187229261583304076858168373445962783639055436081747664597383649937) (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G009082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((37400094609385915960613278208712849165016641620877067740624552201872080276715492959750206187229261583304076858168373445962783639055436081747664597383649937 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760) * (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 : Int) = (19100172476316119877064848095675997710646623020453169762880891870572615656947500253401639090795809452878126120934109753762109738560098243484087740497911283656601881824193 : Int) * 234985778639814154148643916635748751547493217669444555111697680545549530750348975319368250519018060406954776859331909448169498253505802826145705305581813760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) + ((q11EdgeS000G009082P05LogUp - q11EdgeS000G009082P05LogDown) / q11EdgeS000G009082P05LogDown)) + ((q11EdgeS000G009082P05LogK : Rat) * L2.hi)) = N3.frac (19100172476316119877064848095675997710646623020453169762880891870572615656947500253401639090795809452878126120934109753762109738560098243484087740497911283656601881824193) (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937120523509 : Int) * 22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 ≤ (19100172476298286496358334286335269375767349483674920057931495593050456151128909961538924915198765036364755446199188388616585320186390020196216072297630566491022495560767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12248725604884134884846858574398290386446908970890422866758987197835510157020497089995348766871390710927441294631808729915669932951776911852651034853144584652658093064192 rfl
  have hInt114 : (19100172476298286496358334286335269375767349483674920057931495593050456151128909961538924915198765036364755446199188388616585320186390020196216072297630566491022495560767 : Int) * 1099511627776 < ((937120523509 : Int)+1) * 22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10161264576067379754878246390406239904871337648281154120669456762883553673388455176637518142062063841432595255826327775990387258277643065921559447322855415347341906935807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) + ((q11EdgeS000G009082P05LogK : Rat) * L2.lo))) = N3.frac (937120523509) 1099511627776 := root129_rdn_cert (937120523509 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937120523511 : Int)-1) * 22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 < (19100172476316119877064848095675997710646623020453169762880891870572615656947500253401639090795809452878126120934109753762109738560098243484087740497911283656601881824193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9446744873300731679568478506109842962542598192821270686195181390426401494215335155498684913126261204824232246689296591241184010247005475561668263548000493303233687584767 rfl
  have hInt118 : (19100172476316119877064848095675997710646623020453169762880891870572615656947500253401639090795809452878126120934109753762109738560098243484087740497911283656601881824193 : Int) * 1099511627776 ≤ (937120523511 : Int) * 22409990180951514639725104964804530291318246619171576987428443960719063830408952266632866908933454552360036550458136505906057191229419977774210482176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12963245307650782960156626458694687328775648426350306301233262570292662336193617111134181995807193347535804303768839914664873180982414502212542218627999506696766312415232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) + ((q11EdgeS000G009082P05LogUp - q11EdgeS000G009082P05LogDown) / q11EdgeS000G009082P05LogDown)) + ((q11EdgeS000G009082P05LogK : Rat) * L2.hi))) = N3.frac (937120523511) 1099511627776 := root129_rup_cert (937120523511 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G009082P05LogPositive.lo = N3.frac (937120523509) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G009082P05LogPositive.hi = N3.frac (937120523511) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937120523509 : Int) * 1099511627776 = (937120523509 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) + ((q11EdgeS000G009082P05LogK : Rat) * L2.lo))) = q11EdgeS000G009082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937120523511 : Int) * 1099511627776 = (937120523511 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P05LogY * q11EdgeS000G009082P05LogP6) / ((1 : Rat) - (q11EdgeS000G009082P05LogY ^ 2))))) + ((q11EdgeS000G009082P05LogUp - q11EdgeS000G009082P05LogDown) / q11EdgeS000G009082P05LogDown)) + ((q11EdgeS000G009082P05LogK : Rat) * L2.hi))) = q11EdgeS000G009082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G009082P05LogValue : QI := ⟨((937120523509 : Rat) / 1099511627776), ((937120523511 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P05LogValue_exact : logI q11EdgeS000G009082P05LogArgument = q11EdgeS000G009082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P05LogArgument q11EdgeS000G009082P05LogK q11EdgeS000G009082P05LogPositive q11EdgeS000G009082P05LogValue q11EdgeS000G009082P05LogK_exact q11EdgeS000G009082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P05LogArgument = N3.frac (916131905550122169674561882539769494317049) (390666480504291044688408183365389506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390666480504291044688408183365389506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390666480504291044688408183365389506249999 rfl
  have hInt7 : (0 : Int) * 390666480504291044688408183365389506250000 < (916131905550122169674561882539769494317049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916131905550122169674561882539769494317048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P05LogPositive.lo = N3.frac (937120523509) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082P05LogPositive.hi = N3.frac (937120523511) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082P05LogValue.lo = N3.frac (937120523509) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082P05LogValue.hi = N3.frac (937120523511) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937120523509 : Int) * 1099511627776 = (937120523509 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082P05LogPositive.lo = q11EdgeS000G009082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937120523511 : Int) * 1099511627776 = (937120523511 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082P05LogPositive.hi = q11EdgeS000G009082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P05AtanMagnitude : Rat := ((50373209486985089303 : Rat) / 548887237500000000)
def q11EdgeS000G009082P05AtanReduced : Rat := ((548887237500000000 : Rat) / 50373209486985089303)
def q11EdgeS000G009082P05AtanRatio : Rat := ((548887237500000000 : Rat) / 50373209486985089303)
def q11EdgeS000G009082P05AtanDown : Rat := ((11980731545 : Rat) / 1099511627776)
def q11EdgeS000G009082P05AtanUp : Rat := ((5990365773 : Rat) / 549755813888)
def q11EdgeS000G009082P05AtanIndex : Nat := 0
theorem q11EdgeS000G009082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P05AtanArgument = q11EdgeS000G009082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P05AtanArgument = N3.frac (50373209486985089303) (548887237500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (548887237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548887237499999999 rfl
  have hInt5 : (0 : Int) * 548887237500000000 ≤ (50373209486985089303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50373209486985089303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P05AtanMagnitude = N3.frac (50373209486985089303) (548887237500000000) := rfl
  have hInt8 : (548887237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (548887237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50373209486985089303 : Int) * 548887237500000000 = (50373209486985089303 : Int) * 548887237500000000 := rfl
  have hBridge11 : q11EdgeS000G009082P05AtanArgument = q11EdgeS000G009082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P05AtanMagnitude = q11EdgeS000G009082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P05AtanMagnitude = N3.frac (50373209486985089303) (548887237500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (548887237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548887237499999999 rfl
  have hInt5 : (1 : Int) * 548887237500000000 < (50373209486985089303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49824322249485089302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (548887237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 548887237500000000 * (50373209486985089303 : Int) = (548887237500000000 : Int) * 1 * (50373209486985089303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P05AtanMagnitude) = N3.frac (548887237500000000) (50373209486985089303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P05AtanReduced = N3.frac (548887237500000000) (50373209486985089303) := rfl
  have hInt14 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (548887237500000000 : Int) * 50373209486985089303 = (548887237500000000 : Int) * 50373209486985089303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P05AtanMagnitude) = q11EdgeS000G009082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P05AtanIndex_exact : atIdx q11EdgeS000G009082P05AtanReduced = q11EdgeS000G009082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P05AtanReduced = N3.frac (548887237500000000) (50373209486985089303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50373209486985089303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50373209486985089302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (548887237500000000 : Int) * 8 < (1 : Int) * 50373209486985089303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45982111586985089302 rfl
  have hBridge13 : q11EdgeS000G009082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P05AtanIndex]
theorem q11EdgeS000G009082P05AtanRatio_exact : (q11EdgeS000G009082P05AtanReduced - (q11EdgeS000G009082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P05AtanReduced * ((q11EdgeS000G009082P05AtanIndex : Rat) / 4)) = q11EdgeS000G009082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P05AtanReduced = N3.frac (548887237500000000) (50373209486985089303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((548887237500000000 : Int) * 1 - (0 : Int) * 50373209486985089303) * (50373209486985089303 : Int) = (548887237500000000 : Int) * 50373209486985089303 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P05AtanReduced - ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (548887237500000000) (50373209486985089303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (548887237500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50373209486985089303 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P05AtanReduced * ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P05AtanReduced * ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (548887237500000000 : Int) * 1 * (50373209486985089303 : Int) = (548887237500000000 : Int) * 50373209486985089303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P05AtanReduced - ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P05AtanReduced * ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (548887237500000000) (50373209486985089303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P05AtanRatio = N3.frac (548887237500000000) (50373209486985089303) := rfl
  have hInt35 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50373209486985089303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (548887237500000000 : Int) * 50373209486985089303 = (548887237500000000 : Int) * 50373209486985089303 := rfl
  have hBridge38 : ((q11EdgeS000G009082P05AtanReduced - ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P05AtanReduced * ((q11EdgeS000G009082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P05AtanDown_exact : rdn q11EdgeS000G009082P05AtanRatio = q11EdgeS000G009082P05AtanDown := by
  have hBridge1 : q11EdgeS000G009082P05AtanRatio = N3.frac (548887237500000000) (50373209486985089303) := rfl
  have hInt2 : 0 < (50373209486985089303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11980731545 : Int) * 50373209486985089303 ≤ (548887237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45481382442905836865 rfl
  have hInt4 : (548887237500000000 : Int) * 1099511627776 < ((11980731545 : Int)+1) * 50373209486985089303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4891827044079252437 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P05AtanRatio) = N3.frac (11980731545) 1099511627776 := root129_rdn_cert (11980731545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11980731545 : Int) * 1099511627776 = (11980731545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P05AtanRatio) = q11EdgeS000G009082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P05AtanUp_exact : rup q11EdgeS000G009082P05AtanRatio = q11EdgeS000G009082P05AtanUp := by
  have hBridge1 : q11EdgeS000G009082P05AtanRatio = N3.frac (548887237500000000) (50373209486985089303) := rfl
  have hInt2 : 0 < (50373209486985089303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11980731546 : Int)-1) * 50373209486985089303 < (548887237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45481382442905836864 rfl
  have hInt4 : (548887237500000000 : Int) * 1099511627776 ≤ (11980731546 : Int) * 50373209486985089303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4891827044079252438 rfl
  have hBridge5 : (rup q11EdgeS000G009082P05AtanRatio) = N3.frac (11980731546) 1099511627776 := root129_rup_cert (11980731546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P05AtanUp = N3.frac (5990365773) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11980731546 : Int) * 549755813888 = (5990365773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P05AtanRatio) = q11EdgeS000G009082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P05AtanH0 : Rat := ((1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G009082P05AtanH1 : Rat := ((493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G009082P05AtanH2 : Rat := ((1224321183925872250957719287812376926466648090544149963201709809268950039893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G009082P05AtanH3 : Rat := ((144675301837265623648931255742670687323066544431199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G009082P05AtanH4 : Rat := ((13296892174405740698984711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G009082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P05AtanP1 : Rat := ((143537928353358087025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G009082P05AtanP2 : Rat := ((20603136875973759432086306065967473350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G009082P05AtanP3 : Rat := ((2957331584757951444460447406902369956312849844049517088140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G009082P05AtanP4 : Rat := ((424489249130109763351141068812118310797240215091532255551705622765419564187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G009082P05AtanP5 : Rat := ((60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G009082P05AtanP6 : Rat := ((8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G009082P05AtanH6_exact : hsum (-q11EdgeS000G009082P05AtanDown ^ 2) 6 0 = q11EdgeS000G009082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge8 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (-143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P05AtanH5_exact : hsum (-q11EdgeS000G009082P05AtanDown ^ 2) 5 1 = q11EdgeS000G009082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge8 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (-143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-143537928353358087025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH6)) = q11EdgeS000G009082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P05AtanDown ^ 2) 5 0 q11EdgeS000G009082P05AtanH6 q11EdgeS000G009082P05AtanH5 q11EdgeS000G009082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60f4bbb38141519e : q11EdgeS000G009082P05AtanH4 = N3.frac (13296892174405740698984711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanH4_exact : hsum (-q11EdgeS000G009082P05AtanDown ^ 2) 4 2 = q11EdgeS000G009082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge8 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (-143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P05AtanH4 = N3.frac (13296892174405740698984711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60f4bbb38141519e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-143537928353358087025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-143537928353358087025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH5) = N3.frac (-143537928353358087025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-143537928353358087025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296892174405740698984711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH5)) = N3.frac (13296892174405740698984711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296892174405740698984711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296892174405740698984711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH5)) = q11EdgeS000G009082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P05AtanDown ^ 2) 4 1 q11EdgeS000G009082P05AtanH5 q11EdgeS000G009082P05AtanH4 q11EdgeS000G009082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f987026f7cd72e2 : q11EdgeS000G009082P05AtanH3 = N3.frac (144675301837265623648931255742670687323066544431199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanH3_exact : hsum (-q11EdgeS000G009082P05AtanDown ^ 2) 3 3 = q11EdgeS000G009082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge8 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (-143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P05AtanH3 = N3.frac (144675301837265623648931255742670687323066544431199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f987026f7cd72e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P05AtanH4 = N3.frac (13296892174405740698984711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60f4bbb38141519e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-143537928353358087025 : Int) * (13296892174405740698984711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1908608356252179033363242320190231838682474775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH4) = N3.frac (-1908608356252179033363242320190231838682474775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1908608356252179033363242320190231838682474775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144675301837265623648931255742670687323066544431199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH4)) = N3.frac (144675301837265623648931255742670687323066544431199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144675301837265623648931255742670687323066544431199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144675301837265623648931255742670687323066544431199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH4)) = q11EdgeS000G009082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P05AtanDown ^ 2) 3 2 q11EdgeS000G009082P05AtanH4 q11EdgeS000G009082P05AtanH3 q11EdgeS000G009082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d8c5115f22ad1fd5 : q11EdgeS000G009082P05AtanH2 = N3.frac (1224321183925872250957719287812376926466648090544149963201709809268950039893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanH2_exact : hsum (-q11EdgeS000G009082P05AtanDown ^ 2) 2 4 = q11EdgeS000G009082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge8 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (-143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P05AtanH2 = N3.frac (1224321183925872250957719287812376926466648090544149963201709809268950039893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8c5115f22ad1fd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P05AtanH3 = N3.frac (144675301837265623648931255742670687323066544431199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f987026f7cd72e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-143537928353358087025 : Int) * (144675301837265623648931255742670687323066544431199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-20766393109617888701176040493121000359649998130794955312657645367092975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH3) = N3.frac (-20766393109617888701176040493121000359649998130794955312657645367092975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-20766393109617888701176040493121000359649998130794955312657645367092975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224321183925872250957719287812376926466648090544149963201709809268950039893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH3)) = N3.frac (1224321183925872250957719287812376926466648090544149963201709809268950039893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224321183925872250957719287812376926466648090544149963201709809268950039893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224321183925872250957719287812376926466648090544149963201709809268950039893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH3)) = q11EdgeS000G009082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P05AtanDown ^ 2) 2 3 q11EdgeS000G009082P05AtanH3 q11EdgeS000G009082P05AtanH2 q11EdgeS000G009082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af5cefc87bf0da98 : q11EdgeS000G009082P05AtanH1 = N3.frac (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanH1_exact : hsum (-q11EdgeS000G009082P05AtanDown ^ 2) 1 5 = q11EdgeS000G009082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge8 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (-143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P05AtanH1 = N3.frac (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af5cefc87bf0da98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P05AtanH2 = N3.frac (1224321183925872250957719287812376926466648090544149963201709809268950039893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8c5115f22ad1fd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-143537928353358087025 : Int) * (1224321183925872250957719287812376926466648090544149963201709809268950039893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-35147305275970079990279288036234929695671587175273507995559898876284121174842472306177583137665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH2) = N3.frac (-35147305275970079990279288036234929695671587175273507995559898876284121174842472306177583137665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-35147305275970079990279288036234929695671587175273507995559898876284121174842472306177583137665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH2)) = N3.frac (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH2)) = q11EdgeS000G009082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P05AtanDown ^ 2) 1 4 q11EdgeS000G009082P05AtanH2 q11EdgeS000G009082P05AtanH1 q11EdgeS000G009082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_302b2d807e7d57af : q11EdgeS000G009082P05AtanH0 = N3.frac (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanH0_exact : hsum (-q11EdgeS000G009082P05AtanDown ^ 2) 0 6 = q11EdgeS000G009082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge8 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (-143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P05AtanH0 = N3.frac (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_302b2d807e7d57af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P05AtanH1 = N3.frac (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af5cefc87bf0da98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-143537928353358087025 : Int) * (493377857992454258953259734837130303543529073077211516349771051508056472534153124582998064499211391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-70818435631654180045632095012888940026656334958062537154619151546502310932150825247707208287301857608856749744849301775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH1) = N3.frac (-70818435631654180045632095012888940026656334958062537154619151546502310932150825247707208287301857608856749744849301775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-70818435631654180045632095012888940026656334958062537154619151546502310932150825247707208287301857608856749744849301775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH1)) = N3.frac (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P05AtanDown ^ 2)) * q11EdgeS000G009082P05AtanH1)) = q11EdgeS000G009082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P05AtanDown ^ 2) 0 5 q11EdgeS000G009082P05AtanH1 q11EdgeS000G009082P05AtanH0 q11EdgeS000G009082P05AtanH1_exact hBridge33
theorem q11EdgeS000G009082P05AtanP0_exact : (q11EdgeS000G009082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e390d924a8bd03cd : q11EdgeS000G009082P05AtanP1 = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanP1_exact : (q11EdgeS000G009082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P05AtanP1 = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e390d924a8bd03cd
  have hBridge2 : q11EdgeS000G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge10 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (143537928353358087025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05AtanP0 * (q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143537928353358087025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (143537928353358087025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P05AtanP0 * (q11EdgeS000G009082P05AtanDown ^ 2)) = q11EdgeS000G009082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05AtanDown ^ 2) 0 q11EdgeS000G009082P05AtanP0 q11EdgeS000G009082P05AtanP1 q11EdgeS000G009082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b33fcecb72f14a2 : q11EdgeS000G009082P05AtanP2 = N3.frac (20603136875973759432086306065967473350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanP2_exact : (q11EdgeS000G009082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P05AtanP2 = N3.frac (20603136875973759432086306065967473350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b33fcecb72f14a2
  have hBridge2 : q11EdgeS000G009082P05AtanP1 = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e390d924a8bd03cd
  have hBridge3 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge10 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143537928353358087025 : Int) * (143537928353358087025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20603136875973759432086306065967473350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05AtanP1 * (q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (20603136875973759432086306065967473350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20603136875973759432086306065967473350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20603136875973759432086306065967473350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P05AtanP1 * (q11EdgeS000G009082P05AtanDown ^ 2)) = q11EdgeS000G009082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05AtanDown ^ 2) 1 q11EdgeS000G009082P05AtanP1 q11EdgeS000G009082P05AtanP2 q11EdgeS000G009082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_799de549bcfa237c : q11EdgeS000G009082P05AtanP3 = N3.frac (2957331584757951444460447406902369956312849844049517088140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanP3_exact : (q11EdgeS000G009082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P05AtanP3 = N3.frac (2957331584757951444460447406902369956312849844049517088140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_799de549bcfa237c
  have hBridge2 : q11EdgeS000G009082P05AtanP2 = N3.frac (20603136875973759432086306065967473350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b33fcecb72f14a2
  have hBridge3 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge10 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20603136875973759432086306065967473350625 : Int) * (143537928353358087025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2957331584757951444460447406902369956312849844049517088140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05AtanP2 * (q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (2957331584757951444460447406902369956312849844049517088140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2957331584757951444460447406902369956312849844049517088140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2957331584757951444460447406902369956312849844049517088140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P05AtanP2 * (q11EdgeS000G009082P05AtanDown ^ 2)) = q11EdgeS000G009082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05AtanDown ^ 2) 2 q11EdgeS000G009082P05AtanP2 q11EdgeS000G009082P05AtanP3 q11EdgeS000G009082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ba0881b76f56dd56 : q11EdgeS000G009082P05AtanP4 = N3.frac (424489249130109763351141068812118310797240215091532255551705622765419564187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanP4_exact : (q11EdgeS000G009082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P05AtanP4 = N3.frac (424489249130109763351141068812118310797240215091532255551705622765419564187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba0881b76f56dd56
  have hBridge2 : q11EdgeS000G009082P05AtanP3 = N3.frac (2957331584757951444460447406902369956312849844049517088140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_799de549bcfa237c
  have hBridge3 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge10 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2957331584757951444460447406902369956312849844049517088140625 : Int) * (143537928353358087025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (424489249130109763351141068812118310797240215091532255551705622765419564187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05AtanP3 * (q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (424489249130109763351141068812118310797240215091532255551705622765419564187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424489249130109763351141068812118310797240215091532255551705622765419564187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (424489249130109763351141068812118310797240215091532255551705622765419564187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P05AtanP3 * (q11EdgeS000G009082P05AtanDown ^ 2)) = q11EdgeS000G009082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05AtanDown ^ 2) 3 q11EdgeS000G009082P05AtanP3 q11EdgeS000G009082P05AtanP4 q11EdgeS000G009082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b73e433160bf0360 : q11EdgeS000G009082P05AtanP5 = N3.frac (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanP5_exact : (q11EdgeS000G009082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P05AtanP5 = N3.frac (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b73e433160bf0360
  have hBridge2 : q11EdgeS000G009082P05AtanP4 = N3.frac (424489249130109763351141068812118310797240215091532255551705622765419564187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba0881b76f56dd56
  have hBridge3 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge10 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (424489249130109763351141068812118310797240215091532255551705622765419564187890625 : Int) * (143537928353358087025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05AtanP4 * (q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P05AtanP4 * (q11EdgeS000G009082P05AtanDown ^ 2)) = q11EdgeS000G009082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05AtanDown ^ 2) 4 q11EdgeS000G009082P05AtanP4 q11EdgeS000G009082P05AtanP5 q11EdgeS000G009082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_889ab846745b9273 : q11EdgeS000G009082P05AtanP6 = N3.frac (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanP6_exact : (q11EdgeS000G009082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P05AtanP6 = N3.frac (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_889ab846745b9273
  have hBridge2 : q11EdgeS000G009082P05AtanP5 = N3.frac (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b73e433160bf0360
  have hBridge3 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11980731545 : Int) * (11980731545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143537928353358087025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P05AtanDown ^ 2) = (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanDown) := pow_two q11EdgeS000G009082P05AtanDown
  have hBridge10 : (q11EdgeS000G009082P05AtanDown ^ 2) = N3.frac (143537928353358087025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60930307428408466879287356759031545049059904033800075361201695055532089130517770526067228919931640625 : Int) * (143537928353358087025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P05AtanP5 * (q11EdgeS000G009082P05AtanDown ^ 2)) = N3.frac (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P05AtanP5 * (q11EdgeS000G009082P05AtanDown ^ 2)) = q11EdgeS000G009082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P05AtanDown ^ 2) 5 q11EdgeS000G009082P05AtanP5 q11EdgeS000G009082P05AtanP6 q11EdgeS000G009082P05AtanP5_exact hBridge19
def q11EdgeS000G009082P05AtanSeries : QI := ⟨((336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Rat) / (9009 * 2 ^ 520)), ((336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G009082P05AtanShifted : QI := ⟨((336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Rat) / (9009 * 2 ^ 520)), ((336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G009082P05AtanPositive : QI := ⟨((4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G009082P05AtanValue : QI := ⟨((1715128568763 : Rat) / 1099511627776), ((1715128568765 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2fdcc3301b85f242 : q11EdgeS000G009082P05AtanSeries.lo = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e915110aa0983c86 : q11EdgeS000G009082P05AtanSeries.hi = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanSeries_exact : atser q11EdgeS000G009082P05AtanRatio = q11EdgeS000G009082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P05AtanRatio q11EdgeS000G009082P05AtanDown q11EdgeS000G009082P05AtanUp q11EdgeS000G009082P05AtanH0 q11EdgeS000G009082P05AtanP6 q11EdgeS000G009082P05AtanSeries
    q11EdgeS000G009082P05AtanDown_exact q11EdgeS000G009082P05AtanUp_exact q11EdgeS000G009082P05AtanH0_exact q11EdgeS000G009082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P05AtanDown = N3.frac (11980731545) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P05AtanUp = N3.frac (5990365773) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G009082P05AtanH0 = N3.frac (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_302b2d807e7d57af
  have hBridge7 : q11EdgeS000G009082P05AtanP6 = N3.frac (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_889ab846745b9273
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11980731545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11980731545 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (11980731545 : Int) * (1789428347078595998451506354103074339970459458095693831854492314931122299746738797053096522614848215327472041427369163607793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (21438660645361743672958733329370642926364137997750684719961041927455371438828699016729386548421517898760796791834428564796151602930185 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanH0) = N3.frac (21438660645361743672958733329370642926364137997750684719961041927455371438828699016729386548421517898760796791834428564796151602930185) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11980731545 : Int) * (8745810102206976548257096302566235242620807623056422247604418469293987881316062507152714968727709504642926425019775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (104781202978090798050779008442258159023157838362928547336714057036451094488531066194636320358229757777871832581348500271275634765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanP6) = N3.frac (104781202978090798050779008442258159023157838362928547336714057036451094488531066194636320358229757777871832581348500271275634765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (104781202978090798050779008442258159023157838362928547336714057036451094488531066194636320358229757777871832581348500271275634765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (104781202978090798050779008442258159023157838362928547336714057036451094488531066194636320358229757777871832581348500271275634765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanP6) / (13 : Rat)) = N3.frac (104781202978090798050779008442258159023157838362928547336714057036451094488531066194636320358229757777871832581348500271275634765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((21438660645361743672958733329370642926364137997750684719961041927455371438828699016729386548421517898760796791834428564796151602930185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (104781202978090798050779008442258159023157838362928547336714057036451094488531066194636320358229757777871832581348500271275634765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanH0) - ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanP6) / (13 : Rat))) = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((21438660645361743672958733329370642926364137997750684719961041927455371438828699016729386548421517898760796791834428564796151602930185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (104781202978090798050779008442258159023157838362928547336714057036451094488531066194636320358229757777871832581348500271275634765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (336930755097739930664734255420250932453034748765592906661789453818359823626848948991546004017376122534874050116638939831924047659817692322211538621399104771405 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanH0) + ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanP6) / (13 : Rat))) = N3.frac (336930755097739930664734255420250932453034748765592906661789453818359823626848948991546004017376122534874050116638939831924047659817692322211538621399104771405) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5990365773 : Int) * 1099511627776 - (11980731545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G009082P05AtanUp - q11EdgeS000G009082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((336930755097739930664734255420250932453034748765592906661789453818359823626848948991546004017376122534874050116638939831924047659817692322211538621399104771405 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanH0) + ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P05AtanUp - q11EdgeS000G009082P05AtanDown)) = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P05AtanSeries.lo = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fdcc3301b85f242
  have hBridge52 : q11EdgeS000G009082P05AtanSeries.hi = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e915110aa0983c86
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanH0) - ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanP6) / (13 : Rat))) = q11EdgeS000G009082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanH0) + ((q11EdgeS000G009082P05AtanDown * q11EdgeS000G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P05AtanUp - q11EdgeS000G009082P05AtanDown)) = q11EdgeS000G009082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a07d30a45ebf874 : q11EdgeS000G009082P05AtanShifted.lo = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85d5ec2b4d02b976 : q11EdgeS000G009082P05AtanShifted.hi = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanShifted_exact : atanS q11EdgeS000G009082P05AtanReduced = q11EdgeS000G009082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P05AtanReduced q11EdgeS000G009082P05AtanRatio q11EdgeS000G009082P05AtanIndex q11EdgeS000G009082P05AtanSeries q11EdgeS000G009082P05AtanShifted
    q11EdgeS000G009082P05AtanIndex_exact q11EdgeS000G009082P05AtanRatio_exact q11EdgeS000G009082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P05AtanSeries.lo = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fdcc3301b85f242
  have hBridge5 : q11EdgeS000G009082P05AtanSeries.hi = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e915110aa0983c86
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P05AtanSeries.lo) = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P05AtanSeries.hi) = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P05AtanShifted.lo = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a07d30a45ebf874
  have hBridge17 : q11EdgeS000G009082P05AtanShifted.hi = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85d5ec2b4d02b976
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P05AtanSeries.lo) = q11EdgeS000G009082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P05AtanSeries.hi) = q11EdgeS000G009082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dae21e930073f823 : q11EdgeS000G009082P05AtanPositive.lo = N3.frac (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9992663fb51c1dad : q11EdgeS000G009082P05AtanPositive.hi = N3.frac (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P05AtanPositive_exact : atanP q11EdgeS000G009082P05AtanMagnitude = q11EdgeS000G009082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P05AtanMagnitude q11EdgeS000G009082P05AtanReduced q11EdgeS000G009082P05AtanShifted q11EdgeS000G009082P05AtanPositive
    q11EdgeS000G009082P05AtanReduced_exact q11EdgeS000G009082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P05AtanMagnitude = N3.frac (50373209486985089303) (548887237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (548887237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548887237499999999 rfl
  have hInt7 : (1 : Int) * 548887237500000000 < (50373209486985089303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49824322249485089302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P05AtanShifted.lo = N3.frac (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a07d30a45ebf874
  have hBridge24 : q11EdgeS000G009082P05AtanShifted.hi = N3.frac (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85d5ec2b4d02b976
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (336930755125863763354531029432767741896241384014082027329058178916449968676113922986573272489039960217373049284817820654396799925482783135106246783723472966989 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P05AtanShifted.hi) = N3.frac (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (336930755097739930664734110193503604819188650385887205691981047721595852607882340305862951496159161430816304350698923325479767529457734573190162633369319615155 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P05AtanShifted.lo) = N3.frac (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P05AtanPositive.lo = N3.frac (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dae21e930073f823
  have hBridge46 : q11EdgeS000G009082P05AtanPositive.hi = N3.frac (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9992663fb51c1dad
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P05AtanShifted.hi) = q11EdgeS000G009082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P05AtanShifted.lo) = q11EdgeS000G009082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P05AtanValue_exact : atanI q11EdgeS000G009082P05AtanArgument = q11EdgeS000G009082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P05AtanArgument q11EdgeS000G009082P05AtanMagnitude q11EdgeS000G009082P05AtanPositive q11EdgeS000G009082P05AtanValue
    q11EdgeS000G009082P05AtanMagnitude_exact q11EdgeS000G009082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P05AtanArgument = N3.frac (50373209486985089303) (548887237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (548887237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548887237499999999 rfl
  have hInt7 : (0 : Int) * 548887237500000000 ≤ (50373209486985089303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50373209486985089303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P05AtanPositive.lo = N3.frac (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dae21e930073f823
  have hBridge10 : q11EdgeS000G009082P05AtanPositive.hi = N3.frac (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9992663fb51c1dad
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715128568763 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1815161487714633292312384985534311941786681957351218471635776251531966726560029059917434556676081608230637353678559512814342871252964755746328404905603774400112748749737951232 rfl
  have hInt13 : (4600142374935009412224973685687294803891204118784798204173891096404045337815918113440024367136161250946771071406386546325130865071709184666833137781979829251614445341692874307 : Int) * 1099511627776 < ((1715128568763 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1133836110939000918382497612337672134445290861928978597209720941985840210620942246576903469500325446946596460051959355157860955169223394855415265599665063999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P05AtanPositive.lo) = N3.frac (1715128568763) 1099511627776 := root129_rdn_cert (1715128568763 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715128568765 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1815161503926934270456428052729149153543714693985840930280600798092242574943926213673967866822622107101250321330146254570531074582741898106339663264914859705878453218101428223 rfl
  have hInt17 : (4600142374937691509931235256097027221415802487846793281342644528462602057801052084267147696045172567934808857359995679811248532133451936378397885032067354758788240903691874749 : Int) * 1099511627776 ≤ (1715128568765 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1133836094726699940238454545142834922688258125294356138564896395425564362237045092820370159353784948075983492400372613401672751839446252495404007240353978694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G009082P05AtanPositive.hi) = N3.frac (1715128568765) 1099511627776 := root129_rup_cert (1715128568765 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P05AtanValue.lo = N3.frac (1715128568763) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P05AtanValue.hi = N3.frac (1715128568765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715128568763 : Int) * 1099511627776 = (1715128568763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P05AtanPositive.lo) = q11EdgeS000G009082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715128568765 : Int) * 1099511627776 = (1715128568765 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P05AtanPositive.hi) = q11EdgeS000G009082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P05 : EV := ⟨⟨((-937535870713 : Rat) / 1099511627776), ((-937535870711 : Rat) / 1099511627776)⟩, ⟨((937120523509 : Rat) / 2199023255552), ((937120523511 : Rat) / 2199023255552)⟩, ⟨((1715128568763 : Rat) / 1099511627776), ((1715128568765 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P05AtU_exact : edge q11EdgeS000G009082P05U q11EdgeS000G009082Y = q11EdgeS000G009082P05 := by
  refine q11Edge082_exact q11EdgeS000G009082P05U q11EdgeS000G009082Y q11EdgeS000G009082P05LogArgument q11EdgeS000G009082P05AtanArgument q11EdgeS000G009082P05LogValue q11EdgeS000G009082P05AtanValue q11EdgeS000G009082P05
    q11EdgeS000G009082P05LogArgument_exact q11EdgeS000G009082P05AtanArgument_exact q11EdgeS000G009082P05LogValue_exact q11EdgeS000G009082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P05U = N3.frac (957090980252716696757) (625033183522515902500) := rfl
  have hBridge5 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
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
  have hInt17 : 0 < (625033183522515902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625033183522515902499 rfl
  have hInt18 : (0 : Int) * 625033183522515902500 ≤ (957090980252716696757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957090980252716696757 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P05LogValue.lo = N3.frac (937120523509) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082P05LogValue.hi = N3.frac (937120523511) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937120523509 : Int) * (2199023255552 : Int) = (937120523509 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.lo) = N3.frac (937120523509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937120523511 : Int) * (2199023255552 : Int) = (937120523511 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.hi) = N3.frac (937120523511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P05AtanValue.lo = N3.frac (1715128568763) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P05AtanValue.hi = N3.frac (1715128568765) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937120523509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261902732043 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261902732043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (957090980252716696757 : Int) * (-1261902732043 : Int) * (1374462506057713603009241415680000 : Int) = (-1207755722794616162210540658084551 : Int) * 625033183522515902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1207755722794616162210540658084551) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1715128568763 : Int) * (4295195331430355009403879424 : Int) = (111792696620296158637734375 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.lo) = N3.frac (111792696620296158637734375) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1207755722794616162210540658084551 : Int) * 4295195331430355009403879424 + (111792696620296158637734375 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-1171982059876121391446465658084551 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.lo)) = N3.frac (-1171982059876121391446465658084551) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937120523511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261902732041 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261902732041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (957090980252716696757 : Int) * (-1261902732041 : Int) * (1374462506057713603009241415680000 : Int) = (-1207755722792701980250035224691037 : Int) * 625033183522515902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1207755722792701980250035224691037) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1715128568765 : Int) * (4295195331430355009403879424 : Int) = (111792696620426519356640625 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.hi) = N3.frac (111792696620426519356640625) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1207755722792701980250035224691037 : Int) * 4295195331430355009403879424 + (111792696620426519356640625 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-1171982059874165494055910224691037 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.hi)) = N3.frac (-1171982059874165494055910224691037) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-937535870713 : Int) * 1374462506057713603009241415680000 ≤ (-1171982059876121391446465658084551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526831804576028752541846731751424 rfl
  have hInt80 : (-1171982059876121391446465658084551 : Int) * 1099511627776 < ((-937535870713 : Int)+1) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 847630701481684850467394683928575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.lo))) = N3.frac (-937535870713) 1099511627776 := root129_rdn_cert (-937535870713 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-937535870711 : Int)-1) * 1374462506057713603009241415680000 < (-1171982059874165494055910224691037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1302901222170750528796331016716287 rfl
  have hInt84 : (-1171982059874165494055910224691037 : Int) * 1099511627776 ≤ (-937535870711 : Int) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71561283886963074212910398963712 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.hi))) = N3.frac (-937535870711) 1099511627776 := root129_rup_cert (-937535870711 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P05.g.lo = N3.frac (-937535870713) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-937535870713 : Int) * 1099511627776 = (-937535870713 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.lo))) = q11EdgeS000G009082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P05.g.hi = N3.frac (-937535870711) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-937535870711 : Int) * 1099511627776 = (-937535870711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P05AtanValue.hi))) = q11EdgeS000G009082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P05.l.lo = N3.frac (937120523509) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937120523509 : Int) * 2199023255552 = (937120523509 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.lo) = q11EdgeS000G009082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P05.l.hi = N3.frac (937120523511) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937120523511 : Int) * 2199023255552 = (937120523511 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P05LogValue.hi) = q11EdgeS000G009082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P05.a.lo = N3.frac (1715128568763) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715128568763 : Int) * 1099511627776 = (1715128568763 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P05AtanValue.lo = q11EdgeS000G009082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P05.a.hi = N3.frac (1715128568765) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715128568765 : Int) * 1099511627776 = (1715128568765 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P05AtanValue.hi = q11EdgeS000G009082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P05_exact : edge (q11EdgeS000G009082X - pinnedEdge 5) q11EdgeS000G009082Y = q11EdgeS000G009082P05 := by
  rw [q11EdgeS000G009082P05U_exact]
  exact q11EdgeS000G009082P05AtU_exact

end Li2Lean.P0.Q11Data
end
