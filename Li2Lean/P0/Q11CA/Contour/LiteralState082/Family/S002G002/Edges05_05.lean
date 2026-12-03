/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G002.Coordinates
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
def q11EdgeS002G002082P05U : Rat := ((152728417702258023397 : Rat) / 100401465370407702500)
def q11EdgeS002G002082P05LogArgument : Rat := ((23536502028730905239136876523461399419609 : Rat) / 10080454248525177093770191071328506250000)
def q11EdgeS002G002082P05AtanArgument : Rat := ((8038337773803053863 : Rat) / 763670345000000000)
theorem q11EdgeS002G002082P05U_exact : q11EdgeS002G002082X - pinnedEdge 5 = q11EdgeS002G002082P05U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (28 : Int) * 200802930740815405000) * (100401465370407702500 : Int) = (152728417702258023397 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 5) = N3.frac (152728417702258023397) (100401465370407702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P05U = N3.frac (152728417702258023397) (100401465370407702500) := rfl
  have hInt9 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (152728417702258023397 : Int) * 100401465370407702500 = (152728417702258023397 : Int) * 100401465370407702500 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 5) = q11EdgeS002G002082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P05LogArgument_exact : q11EdgeS002G002082P05U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P05LogArgument := by
  have hBridge1 : q11EdgeS002G002082P05U = N3.frac (152728417702258023397) (100401465370407702500) := rfl
  have hInt2 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152728417702258023397 : Int) * (152728417702258023397 : Int) * (10080454248525177093770191071328506250000 : Int) = (23325969573835401971111876523461399419609 : Int) * 100401465370407702500 * 100401465370407702500 := rfl
  have hBridge6 : (q11EdgeS002G002082P05U * q11EdgeS002G002082P05U) = N3.frac (23325969573835401971111876523461399419609) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05U ^ 2) = (q11EdgeS002G002082P05U * q11EdgeS002G002082P05U) := pow_two q11EdgeS002G002082P05U
  have hBridge8 : (q11EdgeS002G002082P05U ^ 2) = N3.frac (23325969573835401971111876523461399419609) (10080454248525177093770191071328506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23325969573835401971111876523461399419609 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 10080454248525177093770191071328506250000) * (10080454248525177093770191071328506250000 : Int) = (23536502028730905239136876523461399419609 : Int) * 10080454248525177093770191071328506250000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P05U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (23536502028730905239136876523461399419609) (10080454248525177093770191071328506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P05LogArgument = N3.frac (23536502028730905239136876523461399419609) (10080454248525177093770191071328506250000) := rfl
  have hInt23 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23536502028730905239136876523461399419609 : Int) * 10080454248525177093770191071328506250000 = (23536502028730905239136876523461399419609 : Int) * 10080454248525177093770191071328506250000 := rfl
  have hBridge26 : ((q11EdgeS002G002082P05U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P05AtanArgument_exact : q11EdgeS002G002082P05U / q11EdgeS002G002082Y = q11EdgeS002G002082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P05U = N3.frac (152728417702258023397) (100401465370407702500) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (763670345000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152728417702258023397 : Int) * 40160586148163081 * (763670345000000000 : Int) = (8038337773803053863 : Int) * 100401465370407702500 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P05U / q11EdgeS002G002082Y) = N3.frac (8038337773803053863) (763670345000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P05AtanArgument = N3.frac (8038337773803053863) (763670345000000000) := rfl
  have hInt10 : (763670345000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (763670345000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8038337773803053863 : Int) * 763670345000000000 = (8038337773803053863 : Int) * 763670345000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P05U / q11EdgeS002G002082Y) = q11EdgeS002G002082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P05LogK : Int := 1
def q11EdgeS002G002082P05LogDown : Rat := ((1283605729451 : Rat) / 1099511627776)
def q11EdgeS002G002082P05LogUp : Rat := ((320901432363 : Rat) / 274877906944)
def q11EdgeS002G002082P05LogY : Rat := ((184094101675 : Rat) / 2383117357227)
theorem q11EdgeS002G002082P05LogK_exact : logRed q11EdgeS002G002082P05LogArgument = q11EdgeS002G002082P05LogK := by
  have hBridge1 : q11EdgeS002G002082P05LogArgument = N3.frac (23536502028730905239136876523461399419609) (10080454248525177093770191071328506250000) := rfl
  have hInt2 : (10080454248525177093770191071328506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-481515452526493261963571607574704162711 : Int) * 23536502028730905239136876523461399419609 + (1124273683094508675698820890416643439952 : Int) * 10080454248525177093770191071328506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P05LogArgument.num = (23536502028730905239136876523461399419609 : Int) ∧ q11EdgeS002G002082P05LogArgument.den = (10080454248525177093770191071328506250000 : Nat) := N3.canonical hInt2 (-481515452526493261963571607574704162711) (1124273683094508675698820890416643439952) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23536502028730905239136876523461399419609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23536502028730905239136876523461399419609 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23536502028730905239136876523461399419609 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10080454248525177093770191071328506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10080454248525177093770191071328506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10080454248525177093770191071328506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23536502028730905239136876523461399419609 : Int) * 1 * (40321816994100708375080764285314025000000 : Int) = (23536502028730905239136876523461399419609 : Int) * 10080454248525177093770191071328506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P05LogArgument / pow2z (2 : Int)) = N3.frac (23536502028730905239136876523461399419609) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23536502028730905239136876523461399419609 : Int) * 3 ≤ (4 : Int) * 40321816994100708375080764285314025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90677761890210117782912427570871901741173 rfl
  have hBridge42 : (q11EdgeS002G002082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23536502028730905239136876523461399419609 : Int) * 3 < (2 : Int) * 40321816994100708375080764285314025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10034127902008701032750899000243851741172 rfl
  have hBridge46 : (q11EdgeS002G002082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23536502028730905239136876523461399419609 : Int) - (Nat.log2 10080454248525177093770191071328506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G002082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS002G002082P05LogDown_exact : rdn (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK) = q11EdgeS002G002082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogArgument = N3.frac (23536502028730905239136876523461399419609) (10080454248525177093770191071328506250000) := rfl
  have hInt10 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20160908497050354187540382142657012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23536502028730905239136876523461399419609 : Int) * 1 * (20160908497050354187540382142657012500000 : Int) = (23536502028730905239136876523461399419609 : Int) * 10080454248525177093770191071328506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK) = N3.frac (23536502028730905239136876523461399419609) (20160908497050354187540382142657012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20160908497050354187540382142657012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1283605729451 : Int) * 20160908497050354187540382142657012500000 ≤ (23536502028730905239136876523461399419609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11859970185708971834814256394268105959584 rfl
  have hInt18 : (23536502028730905239136876523461399419609 : Int) * 1099511627776 < ((1283605729451 : Int)+1) * 20160908497050354187540382142657012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8300938311341382352726125748388906540415 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK)) = N3.frac (1283605729451) 1099511627776 := root129_rdn_cert (1283605729451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P05LogDown = N3.frac (1283605729451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283605729451 : Int) * 1099511627776 = (1283605729451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK)) = q11EdgeS002G002082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P05LogUp_exact : rup (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK) = q11EdgeS002G002082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogArgument = N3.frac (23536502028730905239136876523461399419609) (10080454248525177093770191071328506250000) := rfl
  have hInt10 : (10080454248525177093770191071328506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20160908497050354187540382142657012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23536502028730905239136876523461399419609 : Int) * 1 * (20160908497050354187540382142657012500000 : Int) = (23536502028730905239136876523461399419609 : Int) * 10080454248525177093770191071328506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK) = N3.frac (23536502028730905239136876523461399419609) (20160908497050354187540382142657012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20160908497050354187540382142657012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1283605729452 : Int)-1) * 20160908497050354187540382142657012500000 < (23536502028730905239136876523461399419609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11859970185708971834814256394268105959583 rfl
  have hInt18 : (23536502028730905239136876523461399419609 : Int) * 1099511627776 ≤ (1283605729452 : Int) * 20160908497050354187540382142657012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8300938311341382352726125748388906540416 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK)) = N3.frac (1283605729452) 1099511627776 := root129_rup_cert (1283605729452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P05LogUp = N3.frac (320901432363) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283605729452 : Int) * 274877906944 = (320901432363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P05LogArgument / pow2z q11EdgeS002G002082P05LogK)) = q11EdgeS002G002082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P05LogY_exact : logCoordinate q11EdgeS002G002082P05LogDown = q11EdgeS002G002082P05LogY := by
  have hBridge1 : q11EdgeS002G002082P05LogDown = N3.frac (1283605729451) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1283605729451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (184094101675 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P05LogDown - (1 : Rat)) = N3.frac (184094101675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1283605729451 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2383117357227 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P05LogDown + (1 : Rat)) = N3.frac (2383117357227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184094101675 : Int) * 1099511627776 * (2383117357227 : Int) = (184094101675 : Int) * 1099511627776 * (2383117357227 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P05LogDown - (1 : Rat)) / (q11EdgeS002G002082P05LogDown + (1 : Rat))) = N3.frac (184094101675) (2383117357227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P05LogDown = ((q11EdgeS002G002082P05LogDown - (1 : Rat)) / (q11EdgeS002G002082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P05LogDown = N3.frac (184094101675) (2383117357227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt23 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184094101675 : Int) * 2383117357227 = (184094101675 : Int) * 2383117357227 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P05LogDown = q11EdgeS002G002082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P05LogH0 : Rat := ((4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852 : Rat) / 4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727)
def q11EdgeS002G002082P05LogH1 : Rat := ((270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221 : Rat) / 809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663)
def q11EdgeS002G002082P05LogH2 : Rat := ((143081649314443983377726177339860184005309806196825482392697050294576067872 : Rat) / 712357684878822465679240803758342079101835912370368436147392838928257511235)
def q11EdgeS002G002082P05LogH3 : Rat := ((3600477121684095817158029913661147527841000667149 : Rat) / 25086336868655899334973352532379630416521157592543)
def q11EdgeS002G002082P05LogH4 : Rat := ((70456506695764685926684 : Rat) / 631027593146288969903281)
def q11EdgeS002G002082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P05LogP1 : Rat := ((33890638271525237805625 : Rat) / 5679248338316600729129529)
def q11EdgeS002G002082P05LogP2 : Rat := ((1148575362451371158394657242901207765281640625 : Rat) / 32253861688271870573537167541630953392670059761841)
def q11EdgeS002G002082P05LogP3 : Rat := ((38925952136425410960084470886202639030161797834592098356974853515625 : Rat) / 183177690397411491174661920966430820340472091752380455009329587152980502889)
def q11EdgeS002G002082P05LogP4 : Rat := ((1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625 : Rat) / 1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281)
def q11EdgeS002G002082P05LogP5 : Rat := ((44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625 : Rat) / 5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649)
def q11EdgeS002G002082P05LogP6 : Rat := ((1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625 : Rat) / 33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321)
theorem q11EdgeS002G002082P05LogH6_exact : hsum (q11EdgeS002G002082P05LogY ^ 2) 6 0 = q11EdgeS002G002082P05LogH6 := by
  have hBridge1 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt2 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge6 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge8 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P05LogH5_exact : hsum (q11EdgeS002G002082P05LogY ^ 2) 5 1 = q11EdgeS002G002082P05LogH5 := by
  have hBridge1 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt2 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge6 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge8 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33890638271525237805625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5679248338316600729129529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH6)) = q11EdgeS002G002082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 5 0 q11EdgeS002G002082P05LogH6 q11EdgeS002G002082P05LogH5 q11EdgeS002G002082P05LogH6_exact hBridge32
theorem q11EdgeS002G002082P05LogH4_exact : hsum (q11EdgeS002G002082P05LogY ^ 2) 4 2 = q11EdgeS002G002082P05LogH4 := by
  have hBridge1 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt2 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge6 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge8 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogH4 = N3.frac (70456506695764685926684) (631027593146288969903281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33890638271525237805625 : Int) * (1 : Int) * (5679248338316600729129529 : Int) = (3080967115593203436875 : Int) * 5679248338316600729129529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH5) = N3.frac (3080967115593203436875) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (631027593146288969903281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5679248338316600729129529 + (3080967115593203436875 : Int) * 9) * (631027593146288969903281 : Int) = (70456506695764685926684 : Int) * 9 * 5679248338316600729129529 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH5)) = N3.frac (70456506695764685926684) (631027593146288969903281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631027593146288969903281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (631027593146288969903281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70456506695764685926684 : Int) * 631027593146288969903281 = (70456506695764685926684 : Int) * 631027593146288969903281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH5)) = q11EdgeS002G002082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 4 1 q11EdgeS002G002082P05LogH5 q11EdgeS002G002082P05LogH4 q11EdgeS002G002082P05LogH5_exact hBridge32
theorem q11EdgeS002G002082P05LogH3_exact : hsum (q11EdgeS002G002082P05LogY ^ 2) 3 3 = q11EdgeS002G002082P05LogH3 := by
  have hBridge1 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt2 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge6 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge8 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogH3 = N3.frac (3600477121684095817158029913661147527841000667149) (25086336868655899334973352532379630416521157592543) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P05LogH4 = N3.frac (70456506695764685926684) (631027593146288969903281) := rfl
  have hInt19 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631027593146288969903281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3583762409807985619281907504625661488074451084649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33890638271525237805625 : Int) * (70456506695764685926684 : Int) * (3583762409807985619281907504625661488074451084649 : Int) = (2387815982301456839446058433640862823792797500 : Int) * 5679248338316600729129529 * 631027593146288969903281 := rfl
  have hBridge23 : ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH4) = N3.frac (2387815982301456839446058433640862823792797500) (3583762409807985619281907504625661488074451084649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3583762409807985619281907504625661488074451084649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25086336868655899334973352532379630416521157592543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3583762409807985619281907504625661488074451084649 + (2387815982301456839446058433640862823792797500 : Int) * 7) * (25086336868655899334973352532379630416521157592543 : Int) = (3600477121684095817158029913661147527841000667149 : Int) * 7 * 3583762409807985619281907504625661488074451084649 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH4)) = N3.frac (3600477121684095817158029913661147527841000667149) (25086336868655899334973352532379630416521157592543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25086336868655899334973352532379630416521157592543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25086336868655899334973352532379630416521157592543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3600477121684095817158029913661147527841000667149 : Int) * 25086336868655899334973352532379630416521157592543 = (3600477121684095817158029913661147527841000667149 : Int) * 25086336868655899334973352532379630416521157592543 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH4)) = q11EdgeS002G002082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 3 2 q11EdgeS002G002082P05LogH4 q11EdgeS002G002082P05LogH3 q11EdgeS002G002082P05LogH4_exact hBridge32
theorem q11EdgeS002G002082P05LogH2_exact : hsum (q11EdgeS002G002082P05LogY ^ 2) 2 4 = q11EdgeS002G002082P05LogH2 := by
  have hBridge1 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt2 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge6 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge8 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogH2 = N3.frac (143081649314443983377726177339860184005309806196825482392697050294576067872) (712357684878822465679240803758342079101835912370368436147392838928257511235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P05LogH3 = N3.frac (3600477121684095817158029913661147527841000667149) (25086336868655899334973352532379630416521157592543) := rfl
  have hInt19 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25086336868655899334973352532379630416521157592543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142471536975764493135848160751668415820367182474073687229478567785651502247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33890638271525237805625 : Int) * (3600477121684095817158029913661147527841000667149 : Int) * (142471536975764493135848160751668415820367182474073687229478567785651502247 : Int) = (122022467735898048375603317638353636988524744550359032643696501784913125 : Int) * 5679248338316600729129529 * 25086336868655899334973352532379630416521157592543 := rfl
  have hBridge23 : ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH3) = N3.frac (122022467735898048375603317638353636988524744550359032643696501784913125) (142471536975764493135848160751668415820367182474073687229478567785651502247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142471536975764493135848160751668415820367182474073687229478567785651502247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (712357684878822465679240803758342079101835912370368436147392838928257511235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142471536975764493135848160751668415820367182474073687229478567785651502247 + (122022467735898048375603317638353636988524744550359032643696501784913125 : Int) * 5) * (712357684878822465679240803758342079101835912370368436147392838928257511235 : Int) = (143081649314443983377726177339860184005309806196825482392697050294576067872 : Int) * 5 * 142471536975764493135848160751668415820367182474073687229478567785651502247 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH3)) = N3.frac (143081649314443983377726177339860184005309806196825482392697050294576067872) (712357684878822465679240803758342079101835912370368436147392838928257511235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (712357684878822465679240803758342079101835912370368436147392838928257511235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (712357684878822465679240803758342079101835912370368436147392838928257511235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143081649314443983377726177339860184005309806196825482392697050294576067872 : Int) * 712357684878822465679240803758342079101835912370368436147392838928257511235 = (143081649314443983377726177339860184005309806196825482392697050294576067872 : Int) * 712357684878822465679240803758342079101835912370368436147392838928257511235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH3)) = q11EdgeS002G002082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 2 3 q11EdgeS002G002082P05LogH3 q11EdgeS002G002082P05LogH2 q11EdgeS002G002082P05LogH3_exact hBridge32
theorem q11EdgeS002G002082P05LogH1_exact : hsum (q11EdgeS002G002082P05LogY ^ 2) 1 5 = q11EdgeS002G002082P05LogH1 := by
  have hBridge1 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt2 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge6 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge8 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogH1 = N3.frac (270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221) (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P05LogH2 = N3.frac (143081649314443983377726177339860184005309806196825482392697050294576067872) (712357684878822465679240803758342079101835912370368436147392838928257511235) := rfl
  have hInt19 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (712357684878822465679240803758342079101835912370368436147392838928257511235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33890638271525237805625 : Int) * (143081649314443983377726177339860184005309806196825482392697050294576067872 : Int) * (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) = (969825684041809613531595795631819879745512469599396859648217989367038756553126024608146068676000 : Int) * 5679248338316600729129529 * 712357684878822465679240803758342079101835912370368436147392838928257511235 := rfl
  have hBridge23 : ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH2) = N3.frac (969825684041809613531595795631819879745512469599396859648217989367038756553126024608146068676000) (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 + (969825684041809613531595795631819879745512469599396859648217989367038756553126024608146068676000 : Int) * 3) * (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) = (270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221 : Int) * 3 * 809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH2)) = N3.frac (270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221) (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221 : Int) * 809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 = (270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221 : Int) * 809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH2)) = q11EdgeS002G002082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 1 4 q11EdgeS002G002082P05LogH2 q11EdgeS002G002082P05LogH1 q11EdgeS002G002082P05LogH2_exact hBridge32
theorem q11EdgeS002G002082P05LogH0_exact : hsum (q11EdgeS002G002082P05LogY ^ 2) 0 6 = q11EdgeS002G002082P05LogH0 := by
  have hBridge1 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt2 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge6 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge8 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P05LogH0 = N3.frac (4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852) (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P05LogH1 = N3.frac (270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221) (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663) := rfl
  have hInt19 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33890638271525237805625 : Int) * (270680238893049355082834850709407987890943483284476716039418909475545982045699234772625809901193221 : Int) * (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) = (9173526063574372643964427188953363471260797715001621099785162456031973826751319648149034970740465380400102016467165668125 : Int) * 5679248338316600729129529 * 809131239627022636407909764741328504033593912444631957539312074458536829867438326244052991497551663 := rfl
  have hBridge23 : ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH1) = N3.frac (9173526063574372643964427188953363471260797715001621099785162456031973826751319648149034970740465380400102016467165668125) (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 + (9173526063574372643964427188953363471260797715001621099785162456031973826751319648149034970740465380400102016467165668125 : Int) * 1) * (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) = (4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852 : Int) * 1 * 4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH1)) = N3.frac (4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852) (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852 : Int) * 4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 = (4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852 : Int) * 4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P05LogY ^ 2) * q11EdgeS002G002082P05LogH1)) = q11EdgeS002G002082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 0 5 q11EdgeS002G002082P05LogH1 q11EdgeS002G002082P05LogH0 q11EdgeS002G002082P05LogH1_exact hBridge32
theorem q11EdgeS002G002082P05LogP0_exact : (q11EdgeS002G002082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P05LogP0 := by
  have hBridge1 : q11EdgeS002G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P05LogP1_exact : (q11EdgeS002G002082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P05LogP1 := by
  have hBridge1 : q11EdgeS002G002082P05LogP1 = N3.frac (33890638271525237805625) (5679248338316600729129529) := rfl
  have hBridge2 : q11EdgeS002G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt4 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge8 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge10 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33890638271525237805625 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 1 * 5679248338316600729129529 := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogP0 * (q11EdgeS002G002082P05LogY ^ 2)) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33890638271525237805625 : Int) * 5679248338316600729129529 = (33890638271525237805625 : Int) * 5679248338316600729129529 := rfl
  have hBridge19 : (q11EdgeS002G002082P05LogP0 * (q11EdgeS002G002082P05LogY ^ 2)) = q11EdgeS002G002082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 0 q11EdgeS002G002082P05LogP0 q11EdgeS002G002082P05LogP1 q11EdgeS002G002082P05LogP0_exact hBridge19
theorem q11EdgeS002G002082P05LogP2_exact : (q11EdgeS002G002082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P05LogP2 := by
  have hBridge1 : q11EdgeS002G002082P05LogP2 = N3.frac (1148575362451371158394657242901207765281640625) (32253861688271870573537167541630953392670059761841) := rfl
  have hBridge2 : q11EdgeS002G002082P05LogP1 = N3.frac (33890638271525237805625) (5679248338316600729129529) := rfl
  have hBridge3 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt4 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge8 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge10 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge9.trans hBridge8
  have hInt11 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32253861688271870573537167541630953392670059761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33890638271525237805625 : Int) * (33890638271525237805625 : Int) * (32253861688271870573537167541630953392670059761841 : Int) = (1148575362451371158394657242901207765281640625 : Int) * 5679248338316600729129529 * 5679248338316600729129529 := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogP1 * (q11EdgeS002G002082P05LogY ^ 2)) = N3.frac (1148575362451371158394657242901207765281640625) (32253861688271870573537167541630953392670059761841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32253861688271870573537167541630953392670059761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32253861688271870573537167541630953392670059761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1148575362451371158394657242901207765281640625 : Int) * 32253861688271870573537167541630953392670059761841 = (1148575362451371158394657242901207765281640625 : Int) * 32253861688271870573537167541630953392670059761841 := rfl
  have hBridge19 : (q11EdgeS002G002082P05LogP1 * (q11EdgeS002G002082P05LogY ^ 2)) = q11EdgeS002G002082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 1 q11EdgeS002G002082P05LogP1 q11EdgeS002G002082P05LogP2 q11EdgeS002G002082P05LogP1_exact hBridge19
theorem q11EdgeS002G002082P05LogP3_exact : (q11EdgeS002G002082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P05LogP3 := by
  have hBridge1 : q11EdgeS002G002082P05LogP3 = N3.frac (38925952136425410960084470886202639030161797834592098356974853515625) (183177690397411491174661920966430820340472091752380455009329587152980502889) := rfl
  have hBridge2 : q11EdgeS002G002082P05LogP2 = N3.frac (1148575362451371158394657242901207765281640625) (32253861688271870573537167541630953392670059761841) := rfl
  have hBridge3 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt4 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge8 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge10 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge9.trans hBridge8
  have hInt11 : (32253861688271870573537167541630953392670059761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183177690397411491174661920966430820340472091752380455009329587152980502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1148575362451371158394657242901207765281640625 : Int) * (33890638271525237805625 : Int) * (183177690397411491174661920966430820340472091752380455009329587152980502889 : Int) = (38925952136425410960084470886202639030161797834592098356974853515625 : Int) * 32253861688271870573537167541630953392670059761841 * 5679248338316600729129529 := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogP2 * (q11EdgeS002G002082P05LogY ^ 2)) = N3.frac (38925952136425410960084470886202639030161797834592098356974853515625) (183177690397411491174661920966430820340472091752380455009329587152980502889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183177690397411491174661920966430820340472091752380455009329587152980502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183177690397411491174661920966430820340472091752380455009329587152980502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38925952136425410960084470886202639030161797834592098356974853515625 : Int) * 183177690397411491174661920966430820340472091752380455009329587152980502889 = (38925952136425410960084470886202639030161797834592098356974853515625 : Int) * 183177690397411491174661920966430820340472091752380455009329587152980502889 := rfl
  have hBridge19 : (q11EdgeS002G002082P05LogP2 * (q11EdgeS002G002082P05LogY ^ 2)) = q11EdgeS002G002082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 2 q11EdgeS002G002082P05LogP2 q11EdgeS002G002082P05LogP3 q11EdgeS002G002082P05LogP2_exact hBridge19
theorem q11EdgeS002G002082P05LogP4_exact : (q11EdgeS002G002082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P05LogP4 := by
  have hBridge1 : q11EdgeS002G002082P05LogP4 = N3.frac (1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625) (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281) := rfl
  have hBridge2 : q11EdgeS002G002082P05LogP3 = N3.frac (38925952136425410960084470886202639030161797834592098356974853515625) (183177690397411491174661920966430820340472091752380455009329587152980502889) := rfl
  have hBridge3 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt4 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge8 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge10 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge9.trans hBridge8
  have hInt11 : (183177690397411491174661920966430820340472091752380455009329587152980502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38925952136425410960084470886202639030161797834592098356974853515625 : Int) * (33890638271525237805625 : Int) * (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 : Int) = (1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625 : Int) * 183177690397411491174661920966430820340472091752380455009329587152980502889 * 5679248338316600729129529 := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogP3 * (q11EdgeS002G002082P05LogY ^ 2)) = N3.frac (1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625) (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625 : Int) * 1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 = (1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625 : Int) * 1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 := rfl
  have hBridge19 : (q11EdgeS002G002082P05LogP3 * (q11EdgeS002G002082P05LogY ^ 2)) = q11EdgeS002G002082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 3 q11EdgeS002G002082P05LogP3 q11EdgeS002G002082P05LogP4 q11EdgeS002G002082P05LogP3_exact hBridge19
theorem q11EdgeS002G002082P05LogP5_exact : (q11EdgeS002G002082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P05LogP5 := by
  have hBridge1 : q11EdgeS002G002082P05LogP5 = N3.frac (44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625) (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649) := rfl
  have hBridge2 : q11EdgeS002G002082P05LogP4 = N3.frac (1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625) (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281) := rfl
  have hBridge3 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt4 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge8 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge10 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge9.trans hBridge8
  have hInt11 : (1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1319225363230298627502741485892888036129708022228478057134434220799241161458227691650390625 : Int) * (33890638271525237805625 : Int) * (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 : Int) = (44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625 : Int) * 1040311593806171961095883983238850933757477887428812516836258381446690209829563562313782417639709281 * 5679248338316600729129529 := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogP4 * (q11EdgeS002G002082P05LogY ^ 2)) = N3.frac (44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625) (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625 : Int) * 5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 = (44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625 : Int) * 5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 := rfl
  have hBridge19 : (q11EdgeS002G002082P05LogP4 * (q11EdgeS002G002082P05LogY ^ 2)) = q11EdgeS002G002082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 4 q11EdgeS002G002082P05LogP4 q11EdgeS002G002082P05LogP5 q11EdgeS002G002082P05LogP4_exact hBridge19
theorem q11EdgeS002G002082P05LogP6_exact : (q11EdgeS002G002082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P05LogP6 := by
  have hBridge1 : q11EdgeS002G002082P05LogP6 = N3.frac (1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625) (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321) := rfl
  have hBridge2 : q11EdgeS002G002082P05LogP5 = N3.frac (44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625) (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649) := rfl
  have hBridge3 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hInt4 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge8 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge10 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge9.trans hBridge8
  have hInt11 : (5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44709389583859541886911109371843907095697545824082760708671225532463580320033201735788211505588669681549072265625 : Int) * (33890638271525237805625 : Int) * (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 : Int) = (1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625 : Int) * 5908187890455196613316936218466500178513537130466727910515931762685136243467086031495519355643334795757481318487119752458649 * 5679248338316600729129529 := rfl
  have hBridge15 : (q11EdgeS002G002082P05LogP5 * (q11EdgeS002G002082P05LogY ^ 2)) = N3.frac (1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625) (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625 : Int) * 33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 = (1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625 : Int) * 33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 := rfl
  have hBridge19 : (q11EdgeS002G002082P05LogP5 * (q11EdgeS002G002082P05LogY ^ 2)) = q11EdgeS002G002082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05LogY ^ 2) 5 q11EdgeS002G002082P05LogP5 q11EdgeS002G002082P05LogP6 q11EdgeS002G002082P05LogP5_exact hBridge19
def q11EdgeS002G002082P05LogPositive : QI := ⟨((466167733721 : Rat) / 549755813888), ((233083866861 : Rat) / 274877906944)⟩
theorem q11EdgeS002G002082P05LogPositive_exact : logPos q11EdgeS002G002082P05LogArgument q11EdgeS002G002082P05LogK = q11EdgeS002G002082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P05LogArgument q11EdgeS002G002082P05LogK q11EdgeS002G002082P05LogDown q11EdgeS002G002082P05LogUp q11EdgeS002G002082P05LogY q11EdgeS002G002082P05LogH0 q11EdgeS002G002082P05LogP6 q11EdgeS002G002082P05LogPositive
    q11EdgeS002G002082P05LogDown_exact q11EdgeS002G002082P05LogUp_exact q11EdgeS002G002082P05LogY_exact q11EdgeS002G002082P05LogH0_exact q11EdgeS002G002082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P05LogDown = N3.frac (1283605729451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P05LogUp = N3.frac (320901432363) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G002082P05LogY = N3.frac (184094101675) (2383117357227) := rfl
  have hBridge7 : q11EdgeS002G002082P05LogH0 = N3.frac (4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852) (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727) := rfl
  have hBridge8 : q11EdgeS002G002082P05LogP6 = N3.frac (1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625) (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1283605729451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283605729450 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2383117357227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383117357226 rfl
  have hInt15 : (0 : Int) * 2383117357227 ≤ (184094101675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184094101675 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G002082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184094101675 : Int) * (4604430774195393960779359263774009057870678565855789995945509866766693496523373788589108533804445306525107794173115862024852 : Int) * (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 : Int) = (847648547100225822132396326546565567722015658903898986901040531172263376052535233250553301219805728826409735200840564055158375464827100 : Int) * 2383117357227 * 4595257248131819588135394836585055694399417768140788374845724704310661522696622468940959498833704841144707692156648696356727 := rfl
  have hBridge21 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0) = N3.frac (847648547100225822132396326546565567722015658903898986901040531172263376052535233250553301219805728826409735200840564055158375464827100) (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (847648547100225822132396326546565567722015658903898986901040531172263376052535233250553301219805728826409735200840564055158375464827100 : Int) * (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 : Int) = (1695297094200451644264792653093131135444031317807797973802081062344526752105070466501106602439611457652819470401681128110316750929654200 : Int) * 1 * 10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) = N3.frac (1695297094200451644264792653093131135444031317807797973802081062344526752105070466501106602439611457652819470401681128110316750929654200) (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79963277708154011534633340920555513053576249599494034942820051849307021624208708593721973584555562492598372420459013187763669567456665864938485218608788771211867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184094101675 : Int) * (1515229749727282015836936814951378850651517371869405989391967229099997012516050297865092765308794240334423141377335105001926422119140625 : Int) * (79963277708154011534633340920555513053576249599494034942820051849307021624208708593721973584555562492598372420459013187763669567456665864938485218608788771211867 : Int) = (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875 : Int) * 2383117357227 * 33554066259329938023595807744855120324439035708742216943592832303437185989715598959508787892541486634387118416029033733954327835416387950171337346321 := rfl
  have hBridge31 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) = N3.frac (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875) (79963277708154011534633340920555513053576249599494034942820051849307021624208708593721973584555562492598372420459013187763669567456665864938485218608788771211867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2383117357227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (184094101675 : Int) * (184094101675 : Int) * (5679248338316600729129529 : Int) = (33890638271525237805625 : Int) * 2383117357227 * 2383117357227 := rfl
  have hBridge36 : (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) = N3.frac (33890638271525237805625) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G002082P05LogY ^ 2) = (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogY) := pow_two q11EdgeS002G002082P05LogY
  have hBridge38 : (q11EdgeS002G002082P05LogY ^ 2) = N3.frac (33890638271525237805625) (5679248338316600729129529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5679248338316600729129529 - (33890638271525237805625 : Int) * 1) * (5679248338316600729129529 : Int) = (5645357700045075491323904 : Int) * 1 * 5679248338316600729129529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2)) = N3.frac (5645357700045075491323904) (5679248338316600729129529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79963277708154011534633340920555513053576249599494034942820051849307021624208708593721973584555562492598372420459013187763669567456665864938485218608788771211867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5679248338316600729129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79486100737122692870075323874914627317545281846611876481795334173723496904979920592010421850454961660238130108725462995467710054222097245921600247918376876244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5645357700045075491323904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875 : Int) * 5679248338316600729129529 * (79486100737122692870075323874914627317545281846611876481795334173723496904979920592010421850454961660238130108725462995467710054222097245921600247918376876244992 : Int) = (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875 : Int) * 79963277708154011534633340920555513053576249599494034942820051849307021624208708593721973584555562492598372420459013187763669567456665864938485218608788771211867 * (5645357700045075491323904 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))) = N3.frac (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875) (79486100737122692870075323874914627317545281846611876481795334173723496904979920592010421850454961660238130108725462995467710054222097245921600247918376876244992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79486100737122692870075323874914627317545281846611876481795334173723496904979920592010421850454961660238130108725462995467710054222097245921600247918376876244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875 : Int) * (39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 : Int) = (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875 : Int) * 1 * 79486100737122692870075323874914627317545281846611876481795334173723496904979920592010421850454961660238130108725462995467710054222097245921600247918376876244992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2)))) = N3.frac (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875) (39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G002082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G002082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G002082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G002082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((320901432363 : Int) * 1099511627776 - (1283605729451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G002082P05LogUp - q11EdgeS002G002082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1283605729451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1283605729451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1283605729451 : Int) = (1 : Int) * 1099511627776 * (1283605729451 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G002082P05LogUp - q11EdgeS002G002082P05LogDown) / q11EdgeS002G002082P05LogDown) = N3.frac (1) (1283605729451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1695297094200451644264792653093131135444031317807797973802081062344526752105070466501106602439611457652819470401681128110316750929654200 : Int) * 39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 - (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875 : Int) * 10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029) * (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) = (43067513270736573608983159781570732623664437860777625784802466777186792046590229917080771868551512135032234736849543511431971310822115825525311788580212501657475 : Int) * 10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 * 39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) = N3.frac (43067513270736573608983159781570732623664437860777625784802466777186792046590229917080771868551512135032234736849543511431971310822115825525311788580212501657475) (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G002082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((43067513270736573608983159781570732623664437860777625784802466777186792046590229917080771868551512135032234736849543511431971310822115825525311788580212501657475 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472) * (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 : Int) = (112486837596644364179957157551172685851891069637780115516239441933639813489953756756121823592027008862655550010325075635148524584093652313597614334804422750938177706805195745887 : Int) * 278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) + ((q11EdgeS002G002082P05LogK : Rat) * L2.lo)) = N3.frac (112486837596644364179957157551172685851891069637780115516239441933639813489953756756121823592027008862655550010325075635148524584093652313597614334804422750938177706805195745887) (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1695297094200451644264792653093131135444031317807797973802081062344526752105070466501106602439611457652819470401681128110316750929654200 : Int) * 39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 + (278944859607279058944884006232209798313285079049955211032978786502202868764326011104590422970064079651779679791192028360771443824470043182373046875 : Int) * 10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029) * (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) = (43067513270740478837017661688395960999751688797954011775909166150141253749601260757243472432706976400953815633964668426949047999219166625738854369184765724313725 : Int) * 10951037308946118479803973747620759460039747816579182229126627701176409702768890616661527290354221069782131648809770917358698031483516029 * 39743050368561346435037661937457313658772640923305938240897667086861748452489960296005210925227480830119065054362731497733855027111048622960800123959188438122496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) = N3.frac (43067513270740478837017661688395960999751688797954011775909166150141253749601260757243472432706976400953815633964668426949047999219166625738854369184765724313725) (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1283605729451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((43067513270740478837017661688395960999751688797954011775909166150141253749601260757243472432706976400953815633964668426949047999219166625738854369184765724313725 : Int) * 1283605729451 + (1 : Int) * 278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472) * (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) = (43067513270957213108450772648458472991371202898292689546963581483730608860807088885807084691319642150315144725421905164736563243116903708986087146077602121500797 : Int) * 278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 * 1283605729451 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) + ((q11EdgeS002G002082P05LogUp - q11EdgeS002G002082P05LogDown) / q11EdgeS002G002082P05LogDown)) = N3.frac (43067513270957213108450772648458472991371202898292689546963581483730608860807088885807084691319642150315144725421905164736563243116903708986087146077602121500797) (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G002082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((43067513270957213108450772648458472991371202898292689546963581483730608860807088885807084691319642150315144725421905164736563243116903708986087146077602121500797 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472) * (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 : Int) = (112486837596749573292003310724365506302078766414683871160929251348029880772584268344377870393563358987660769691611388701209270485046624250750911922526803846921705653691122144673 : Int) * 278201352579929425045263633562201195611408486463141567686283669608032239167429722072036476476592365810833455380539120484136985189777340360725600867714319066857472 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) + ((q11EdgeS002G002082P05LogUp - q11EdgeS002G002082P05LogDown) / q11EdgeS002G002082P05LogDown)) + ((q11EdgeS002G002082P05LogK : Rat) * L2.hi)) = N3.frac (112486837596749573292003310724365506302078766414683871160929251348029880772584268344377870393563358987660769691611388701209270485046624250750911922526803846921705653691122144673) (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932335467442 : Int) * 132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 ≤ (112486837596644364179957157551172685851891069637780115516239441933639813489953756756121823592027008862655550010325075635148524584093652313597614334804422750938177706805195745887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82670550664507853358807715568139845530370795309837831788399583328363613550606902976388288703136163297105922984148441886468605429281030033507659050111338640535647094525826957312 rfl
  have hInt114 : (112486837596644364179957157551172685851891069637780115516239441933639813489953756756121823592027008862655550010325075635148524584093652313597614334804422750938177706805195745887 : Int) * 1099511627776 < ((932335467442 : Int)+1) * 132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49986191707971311263147981282732764376497417610895413911618188205617823735498120442055618308178403224936091796153186457178867519640812713572953546264278895464352905474173042687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) + ((q11EdgeS002G002082P05LogK : Rat) * L2.lo))) = N3.frac (932335467442) 1099511627776 := root129_rdn_cert (932335467442 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932335467444 : Int)-1) * 132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 < (112486837596749573292003310724365506302078766414683871160929251348029880772584268344377870393563358987660769691611388701209270485046624250750911922526803846921705653691122144673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65692450334762134233117679019642843525259672569745225903614007925617023831538983390015125270171769042649912977834959196342976724629389609196437685195429668267852009450397237247 rfl
  have hInt118 : (112486837596749573292003310724365506302078766414683871160929251348029880772584268344377870393563358987660769691611388701209270485046624250750911922526803846921705653691122144673 : Int) * 1099511627776 ≤ (932335467444 : Int) * 132656742372479164621955696850872609906868212920733245700017771533981437286105023418443907011314566522042014780301628343647472948921842747080612596375617536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66964292037717030388838017831229766381608540350988019796403763608364413454566040028428781741142797479392101802466669147304496224292453137884174911180187867732147990549602762752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) + ((q11EdgeS002G002082P05LogUp - q11EdgeS002G002082P05LogDown) / q11EdgeS002G002082P05LogDown)) + ((q11EdgeS002G002082P05LogK : Rat) * L2.hi))) = N3.frac (932335467444) 1099511627776 := root129_rup_cert (932335467444 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G002082P05LogPositive.lo = N3.frac (466167733721) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G002082P05LogPositive.hi = N3.frac (233083866861) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932335467442 : Int) * 549755813888 = (466167733721 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) + ((q11EdgeS002G002082P05LogK : Rat) * L2.lo))) = q11EdgeS002G002082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932335467444 : Int) * 274877906944 = (233083866861 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P05LogY * q11EdgeS002G002082P05LogP6) / ((1 : Rat) - (q11EdgeS002G002082P05LogY ^ 2))))) + ((q11EdgeS002G002082P05LogUp - q11EdgeS002G002082P05LogDown) / q11EdgeS002G002082P05LogDown)) + ((q11EdgeS002G002082P05LogK : Rat) * L2.hi))) = q11EdgeS002G002082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G002082P05LogValue : QI := ⟨((466167733721 : Rat) / 549755813888), ((233083866861 : Rat) / 274877906944)⟩
theorem q11EdgeS002G002082P05LogValue_exact : logI q11EdgeS002G002082P05LogArgument = q11EdgeS002G002082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P05LogArgument q11EdgeS002G002082P05LogK q11EdgeS002G002082P05LogPositive q11EdgeS002G002082P05LogValue q11EdgeS002G002082P05LogK_exact q11EdgeS002G002082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P05LogArgument = N3.frac (23536502028730905239136876523461399419609) (10080454248525177093770191071328506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10080454248525177093770191071328506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10080454248525177093770191071328506249999 rfl
  have hInt7 : (0 : Int) * 10080454248525177093770191071328506250000 < (23536502028730905239136876523461399419609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23536502028730905239136876523461399419608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P05LogPositive.lo = N3.frac (466167733721) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G002082P05LogPositive.hi = N3.frac (233083866861) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G002082P05LogValue.lo = N3.frac (466167733721) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G002082P05LogValue.hi = N3.frac (233083866861) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (466167733721 : Int) * 549755813888 = (466167733721 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G002082P05LogPositive.lo = q11EdgeS002G002082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233083866861 : Int) * 274877906944 = (233083866861 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G002082P05LogPositive.hi = q11EdgeS002G002082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P05AtanMagnitude : Rat := ((8038337773803053863 : Rat) / 763670345000000000)
def q11EdgeS002G002082P05AtanReduced : Rat := ((763670345000000000 : Rat) / 8038337773803053863)
def q11EdgeS002G002082P05AtanRatio : Rat := ((763670345000000000 : Rat) / 8038337773803053863)
def q11EdgeS002G002082P05AtanDown : Rat := ((52228734829 : Rat) / 549755813888)
def q11EdgeS002G002082P05AtanUp : Rat := ((104457469659 : Rat) / 1099511627776)
def q11EdgeS002G002082P05AtanIndex : Nat := 0
theorem q11EdgeS002G002082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P05AtanArgument = q11EdgeS002G002082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P05AtanArgument = N3.frac (8038337773803053863) (763670345000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (763670345000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763670344999999999 rfl
  have hInt5 : (0 : Int) * 763670345000000000 ≤ (8038337773803053863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8038337773803053863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P05AtanMagnitude = N3.frac (8038337773803053863) (763670345000000000) := rfl
  have hInt8 : (763670345000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (763670345000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038337773803053863 : Int) * 763670345000000000 = (8038337773803053863 : Int) * 763670345000000000 := rfl
  have hBridge11 : q11EdgeS002G002082P05AtanArgument = q11EdgeS002G002082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P05AtanMagnitude = q11EdgeS002G002082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P05AtanMagnitude = N3.frac (8038337773803053863) (763670345000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (763670345000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763670344999999999 rfl
  have hInt5 : (1 : Int) * 763670345000000000 < (8038337773803053863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7274667428803053862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (763670345000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 763670345000000000 * (8038337773803053863 : Int) = (763670345000000000 : Int) * 1 * (8038337773803053863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P05AtanMagnitude) = N3.frac (763670345000000000) (8038337773803053863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P05AtanReduced = N3.frac (763670345000000000) (8038337773803053863) := rfl
  have hInt14 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (763670345000000000 : Int) * 8038337773803053863 = (763670345000000000 : Int) * 8038337773803053863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P05AtanMagnitude) = q11EdgeS002G002082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P05AtanIndex_exact : atIdx q11EdgeS002G002082P05AtanReduced = q11EdgeS002G002082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P05AtanReduced = N3.frac (763670345000000000) (8038337773803053863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8038337773803053863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038337773803053862 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (763670345000000000 : Int) * 8 < (1 : Int) * 8038337773803053863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928975013803053862 rfl
  have hBridge13 : q11EdgeS002G002082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P05AtanIndex]
theorem q11EdgeS002G002082P05AtanRatio_exact : (q11EdgeS002G002082P05AtanReduced - (q11EdgeS002G002082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P05AtanReduced * ((q11EdgeS002G002082P05AtanIndex : Rat) / 4)) = q11EdgeS002G002082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P05AtanReduced = N3.frac (763670345000000000) (8038337773803053863) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((763670345000000000 : Int) * 1 - (0 : Int) * 8038337773803053863) * (8038337773803053863 : Int) = (763670345000000000 : Int) * 8038337773803053863 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P05AtanReduced - ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (763670345000000000) (8038337773803053863) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (763670345000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8038337773803053863 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P05AtanReduced * ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P05AtanReduced * ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (763670345000000000 : Int) * 1 * (8038337773803053863 : Int) = (763670345000000000 : Int) * 8038337773803053863 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P05AtanReduced - ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P05AtanReduced * ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (763670345000000000) (8038337773803053863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P05AtanRatio = N3.frac (763670345000000000) (8038337773803053863) := rfl
  have hInt35 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8038337773803053863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (763670345000000000 : Int) * 8038337773803053863 = (763670345000000000 : Int) * 8038337773803053863 := rfl
  have hBridge38 : ((q11EdgeS002G002082P05AtanReduced - ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P05AtanReduced * ((q11EdgeS002G002082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P05AtanDown_exact : rdn q11EdgeS002G002082P05AtanRatio = q11EdgeS002G002082P05AtanDown := by
  have hBridge1 : q11EdgeS002G002082P05AtanRatio = N3.frac (763670345000000000) (8038337773803053863) := rfl
  have hInt2 : 0 < (8038337773803053863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104457469658 : Int) * 8038337773803053863 ≤ (763670345000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7421736557937811146 rfl
  have hInt4 : (763670345000000000 : Int) * 1099511627776 < ((104457469658 : Int)+1) * 8038337773803053863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616601215865242716 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P05AtanRatio) = N3.frac (104457469658) 1099511627776 := root129_rdn_cert (104457469658 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104457469658 : Int) * 549755813888 = (52228734829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P05AtanRatio) = q11EdgeS002G002082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P05AtanUp_exact : rup q11EdgeS002G002082P05AtanRatio = q11EdgeS002G002082P05AtanUp := by
  have hBridge1 : q11EdgeS002G002082P05AtanRatio = N3.frac (763670345000000000) (8038337773803053863) := rfl
  have hInt2 : 0 < (8038337773803053863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104457469659 : Int)-1) * 8038337773803053863 < (763670345000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7421736557937811145 rfl
  have hInt4 : (763670345000000000 : Int) * 1099511627776 ≤ (104457469659 : Int) * 8038337773803053863 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616601215865242717 rfl
  have hBridge5 : (rup q11EdgeS002G002082P05AtanRatio) = N3.frac (104457469659) 1099511627776 := root129_rup_cert (104457469659 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P05AtanUp = N3.frac (104457469659) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104457469659 : Int) * 1099511627776 = (104457469659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P05AtanRatio) = q11EdgeS002G002082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P05AtanH0 : Rat := ((8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G002082P05AtanH1 : Rat := ((9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G002082P05AtanH2 : Rat := ((19009160437364771571758146572098783608760738766329670997845943248505013917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G002082P05AtanH3 : Rat := ((8980028346973430098615047643342622605725738643759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G002082P05AtanH4 : Rat := ((3299995437263688251508815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G002082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P05AtanP1 : Rat := ((2727840741837997659241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G002082P05AtanP2 : Rat := ((7441115112831277393182709952055395152696081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G002082P05AtanP3 : Rat := ((20298176969487607378891511923661934937233742217560634648274134521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G002082P05AtanP4 : Rat := ((55370194122406034090042679707121034417989622419368299065377001883138446130083152758561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G002082P05AtanP5 : Rat := ((151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G002082P05AtanP6 : Rat := ((412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G002082P05AtanH6_exact : hsum (-q11EdgeS002G002082P05AtanDown ^ 2) 6 0 = q11EdgeS002G002082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge8 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (-2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P05AtanH5_exact : hsum (-q11EdgeS002G002082P05AtanDown ^ 2) 5 1 = q11EdgeS002G002082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge8 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (-2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2727840741837997659241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH6)) = q11EdgeS002G002082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P05AtanDown ^ 2) 5 0 q11EdgeS002G002082P05AtanH6 q11EdgeS002G002082P05AtanH5 q11EdgeS002G002082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2bb7446d026b41a : q11EdgeS002G002082P05AtanH4 = N3.frac (3299995437263688251508815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanH4_exact : hsum (-q11EdgeS002G002082P05AtanDown ^ 2) 4 2 = q11EdgeS002G002082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge8 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (-2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P05AtanH4 = N3.frac (3299995437263688251508815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2bb7446d026b41a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2727840741837997659241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2727840741837997659241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH5) = N3.frac (-2727840741837997659241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2727840741837997659241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299995437263688251508815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH5)) = N3.frac (3299995437263688251508815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299995437263688251508815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299995437263688251508815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH5)) = q11EdgeS002G002082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P05AtanDown ^ 2) 4 1 q11EdgeS002G002082P05AtanH5 q11EdgeS002G002082P05AtanH4 q11EdgeS002G002082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fbee2a53beb3e0de : q11EdgeS002G002082P05AtanH3 = N3.frac (8980028346973430098615047643342622605725738643759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanH3_exact : hsum (-q11EdgeS002G002082P05AtanDown ^ 2) 3 3 = q11EdgeS002G002082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge8 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (-2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P05AtanH3 = N3.frac (8980028346973430098615047643342622605725738643759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fbee2a53beb3e0de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P05AtanH4 = N3.frac (3299995437263688251508815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2bb7446d026b41a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2727840741837997659241 : Int) * (3299995437263688251508815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9001862001647386824321751298482654056477709415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH4) = N3.frac (-9001862001647386824321751298482654056477709415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9001862001647386824321751298482654056477709415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8980028346973430098615047643342622605725738643759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH4)) = N3.frac (8980028346973430098615047643342622605725738643759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8980028346973430098615047643342622605725738643759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8980028346973430098615047643342622605725738643759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH4)) = q11EdgeS002G002082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P05AtanDown ^ 2) 3 2 q11EdgeS002G002082P05AtanH4 q11EdgeS002G002082P05AtanH3 q11EdgeS002G002082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b0b993583cf26252 : q11EdgeS002G002082P05AtanH2 = N3.frac (19009160437364771571758146572098783608760738766329670997845943248505013917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanH2_exact : hsum (-q11EdgeS002G002082P05AtanDown ^ 2) 2 4 = q11EdgeS002G002082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge8 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (-2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P05AtanH2 = N3.frac (19009160437364771571758146572098783608760738766329670997845943248505013917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0b993583cf26252
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P05AtanH3 = N3.frac (8980028346973430098615047643342622605725738643759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fbee2a53beb3e0de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2727840741837997659241 : Int) * (8980028346973430098615047643342622605725738643759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-24496087187734249402199335626626189086747060905328106612914779973326919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH3) = N3.frac (-24496087187734249402199335626626189086747060905328106612914779973326919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-24496087187734249402199335626626189086747060905328106612914779973326919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19009160437364771571758146572098783608760738766329670997845943248505013917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH3)) = N3.frac (19009160437364771571758146572098783608760738766329670997845943248505013917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19009160437364771571758146572098783608760738766329670997845943248505013917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19009160437364771571758146572098783608760738766329670997845943248505013917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH3)) = q11EdgeS002G002082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P05AtanDown ^ 2) 2 3 q11EdgeS002G002082P05AtanH3 q11EdgeS002G002082P05AtanH2 q11EdgeS002G002082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5cb5352666bc9e1f : q11EdgeS002G002082P05AtanH1 = N3.frac (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanH1_exact : hsum (-q11EdgeS002G002082P05AtanDown ^ 2) 1 5 = q11EdgeS002G002082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge8 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (-2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P05AtanH1 = N3.frac (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5cb5352666bc9e1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P05AtanH2 = N3.frac (19009160437364771571758146572098783608760738766329670997845943248505013917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0b993583cf26252
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2727840741837997659241 : Int) * (19009160437364771571758146572098783608760738766329670997845943248505013917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-51853962309178634522248779589628543094911916432817033412056437595966409500939521732098128656997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH2) = N3.frac (-51853962309178634522248779589628543094911916432817033412056437595966409500939521732098128656997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-51853962309178634522248779589628543094911916432817033412056437595966409500939521732098128656997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH2)) = N3.frac (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH2)) = q11EdgeS002G002082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P05AtanDown ^ 2) 1 4 q11EdgeS002G002082P05AtanH2 q11EdgeS002G002082P05AtanH1 q11EdgeS002G002082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b3acee583653ed9 : q11EdgeS002G002082P05AtanH0 = N3.frac (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanH0_exact : hsum (-q11EdgeS002G002082P05AtanDown ^ 2) 0 6 = q11EdgeS002G002082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge8 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (-2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P05AtanH0 = N3.frac (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b3acee583653ed9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P05AtanH1 = N3.frac (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5cb5352666bc9e1f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2727840741837997659241 : Int) * (9585118797412114901283415558792530411460258877793487455997447691445688993923434834816812849513883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-26146677570937999510472355324598383247864407970411018807229114567861904778741473573260222027027360749431908138732742803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH1) = N3.frac (-26146677570937999510472355324598383247864407970411018807229114567861904778741473573260222027027360749431908138732742803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-26146677570937999510472355324598383247864407970411018807229114567861904778741473573260222027027360749431908138732742803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH1)) = N3.frac (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P05AtanDown ^ 2)) * q11EdgeS002G002082P05AtanH1)) = q11EdgeS002G002082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P05AtanDown ^ 2) 0 5 q11EdgeS002G002082P05AtanH1 q11EdgeS002G002082P05AtanH0 q11EdgeS002G002082P05AtanH1_exact hBridge33
theorem q11EdgeS002G002082P05AtanP0_exact : (q11EdgeS002G002082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ef3932753fcb7a1 : q11EdgeS002G002082P05AtanP1 = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanP1_exact : (q11EdgeS002G002082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P05AtanP1 = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ef3932753fcb7a1
  have hBridge2 : q11EdgeS002G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge10 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2727840741837997659241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05AtanP0 * (q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2727840741837997659241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2727840741837997659241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P05AtanP0 * (q11EdgeS002G002082P05AtanDown ^ 2)) = q11EdgeS002G002082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05AtanDown ^ 2) 0 q11EdgeS002G002082P05AtanP0 q11EdgeS002G002082P05AtanP1 q11EdgeS002G002082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_51938e6975a9106e : q11EdgeS002G002082P05AtanP2 = N3.frac (7441115112831277393182709952055395152696081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanP2_exact : (q11EdgeS002G002082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P05AtanP2 = N3.frac (7441115112831277393182709952055395152696081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51938e6975a9106e
  have hBridge2 : q11EdgeS002G002082P05AtanP1 = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ef3932753fcb7a1
  have hBridge3 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge10 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2727840741837997659241 : Int) * (2727840741837997659241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7441115112831277393182709952055395152696081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05AtanP1 * (q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (7441115112831277393182709952055395152696081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7441115112831277393182709952055395152696081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7441115112831277393182709952055395152696081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P05AtanP1 * (q11EdgeS002G002082P05AtanDown ^ 2)) = q11EdgeS002G002082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05AtanDown ^ 2) 1 q11EdgeS002G002082P05AtanP1 q11EdgeS002G002082P05AtanP2 q11EdgeS002G002082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_39f511ab591d23d8 : q11EdgeS002G002082P05AtanP3 = N3.frac (20298176969487607378891511923661934937233742217560634648274134521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanP3_exact : (q11EdgeS002G002082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P05AtanP3 = N3.frac (20298176969487607378891511923661934937233742217560634648274134521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39f511ab591d23d8
  have hBridge2 : q11EdgeS002G002082P05AtanP2 = N3.frac (7441115112831277393182709952055395152696081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51938e6975a9106e
  have hBridge3 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge10 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7441115112831277393182709952055395152696081 : Int) * (2727840741837997659241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (20298176969487607378891511923661934937233742217560634648274134521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05AtanP2 * (q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (20298176969487607378891511923661934937233742217560634648274134521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20298176969487607378891511923661934937233742217560634648274134521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (20298176969487607378891511923661934937233742217560634648274134521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P05AtanP2 * (q11EdgeS002G002082P05AtanDown ^ 2)) = q11EdgeS002G002082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05AtanDown ^ 2) 2 q11EdgeS002G002082P05AtanP2 q11EdgeS002G002082P05AtanP3 q11EdgeS002G002082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98fb5a77452add54 : q11EdgeS002G002082P05AtanP4 = N3.frac (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanP4_exact : (q11EdgeS002G002082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P05AtanP4 = N3.frac (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_98fb5a77452add54
  have hBridge2 : q11EdgeS002G002082P05AtanP3 = N3.frac (20298176969487607378891511923661934937233742217560634648274134521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39f511ab591d23d8
  have hBridge3 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge10 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20298176969487607378891511923661934937233742217560634648274134521 : Int) * (2727840741837997659241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05AtanP3 * (q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P05AtanP3 * (q11EdgeS002G002082P05AtanDown ^ 2)) = q11EdgeS002G002082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05AtanDown ^ 2) 3 q11EdgeS002G002082P05AtanP3 q11EdgeS002G002082P05AtanP4 q11EdgeS002G002082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3147c1c47d37fe97 : q11EdgeS002G002082P05AtanP5 = N3.frac (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanP5_exact : (q11EdgeS002G002082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P05AtanP5 = N3.frac (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3147c1c47d37fe97
  have hBridge2 : q11EdgeS002G002082P05AtanP4 = N3.frac (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_98fb5a77452add54
  have hBridge3 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge10 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55370194122406034090042679707121034417989622419368299065377001883138446130083152758561 : Int) * (2727840741837997659241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05AtanP4 * (q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P05AtanP4 * (q11EdgeS002G002082P05AtanDown ^ 2)) = q11EdgeS002G002082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05AtanDown ^ 2) 4 q11EdgeS002G002082P05AtanP4 q11EdgeS002G002082P05AtanP5 q11EdgeS002G002082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e581922da9b2cf3 : q11EdgeS002G002082P05AtanP6 = N3.frac (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanP6_exact : (q11EdgeS002G002082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P05AtanP6 = N3.frac (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e581922da9b2cf3
  have hBridge2 : q11EdgeS002G002082P05AtanP5 = N3.frac (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3147c1c47d37fe97
  have hBridge3 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52228734829 : Int) * (52228734829 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2727840741837997659241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P05AtanDown ^ 2) = (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanDown) := pow_two q11EdgeS002G002082P05AtanDown
  have hBridge10 : (q11EdgeS002G002082P05AtanDown ^ 2) = N3.frac (2727840741837997659241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151041071410578013801349316932328520523809833632109734042867658139924349902339076696272889338064550023512201 : Int) * (2727840741837997659241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P05AtanP5 * (q11EdgeS002G002082P05AtanDown ^ 2)) = N3.frac (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P05AtanP5 * (q11EdgeS002G002082P05AtanDown ^ 2)) = q11EdgeS002G002082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P05AtanDown ^ 2) 5 q11EdgeS002G002082P05AtanP5 q11EdgeS002G002082P05AtanP6 q11EdgeS002G002082P05AtanP5_exact hBridge19
def q11EdgeS002G002082P05AtanSeries : QI := ⟨((1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Rat) / (45045 * 2 ^ 507)), ((1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G002082P05AtanShifted : QI := ⟨((1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Rat) / (45045 * 2 ^ 507)), ((1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G002082P05AtanPositive : QI := ⟨((531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G002082P05AtanValue : QI := ⟨((1622963931681 : Rat) / 1099511627776), ((1622963931683 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_facd8f751e4196df : q11EdgeS002G002082P05AtanSeries.lo = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bd573e86dc3f981 : q11EdgeS002G002082P05AtanSeries.hi = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanSeries_exact : atser q11EdgeS002G002082P05AtanRatio = q11EdgeS002G002082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P05AtanRatio q11EdgeS002G002082P05AtanDown q11EdgeS002G002082P05AtanUp q11EdgeS002G002082P05AtanH0 q11EdgeS002G002082P05AtanP6 q11EdgeS002G002082P05AtanSeries
    q11EdgeS002G002082P05AtanDown_exact q11EdgeS002G002082P05AtanUp_exact q11EdgeS002G002082P05AtanH0_exact q11EdgeS002G002082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P05AtanDown = N3.frac (52228734829) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082P05AtanUp = N3.frac (104457469659) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082P05AtanH0 = N3.frac (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b3acee583653ed9
  have hBridge7 : q11EdgeS002G002082P05AtanP6 = N3.frac (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e581922da9b2cf3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (52228734829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52228734829 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (52228734829 : Int) * (8711642216541501710604527577283249414166618572648006434276984430757669355268479951613967462656251531755845914991706773357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (454998051252867890316613768120744637875977917454419200411338436171803824314376833494748657179707321231201149064684728799785955150953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanH0) = N3.frac (454998051252867890316613768120744637875977917454419200411338436171803824314376833494748657179707321231201149064684728799785955150953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52228734829 : Int) * (412015988284637108697498049112876598237768671716678206095934632609720069393939909875395663612318854416235008639446116951603899441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21519073797426682124654875182861250538759988647733938242907981261490605752295566292442198546264285705102593858776155311699041890146370330589 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanP6) = N3.frac (21519073797426682124654875182861250538759988647733938242907981261490605752295566292442198546264285705102593858776155311699041890146370330589) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21519073797426682124654875182861250538759988647733938242907981261490605752295566292442198546264285705102593858776155311699041890146370330589 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21519073797426682124654875182861250538759988647733938242907981261490605752295566292442198546264285705102593858776155311699041890146370330589 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanP6) / (13 : Rat)) = N3.frac (21519073797426682124654875182861250538759988647733938242907981261490605752295566292442198546264285705102593858776155311699041890146370330589) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((454998051252867890316613768120744637875977917454419200411338436171803824314376833494748657179707321231201149064684728799785955150953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21519073797426682124654875182861250538759988647733938242907981261490605752295566292442198546264285705102593858776155311699041890146370330589 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanH0) - ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanP6) / (13 : Rat))) = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((454998051252867890316613768120744637875977917454419200411338436171803824314376833494748657179707321231201149064684728799785955150953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21519073797426682124654875182861250538759988647733938242907981261490605752295566292442198546264285705102593858776155311699041890146370330589 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1787691399110354756777127928776112162193496466574733974739980801873610799676304701321495507560206393219443104045478830450750496400955272803031143867574994501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanH0) + ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanP6) / (13 : Rat))) = N3.frac (1787691399110354756777127928776112162193496466574733974739980801873610799676304701321495507560206393219443104045478830450750496400955272803031143867574994501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104457469659 : Int) * 549755813888 - (52228734829 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G002082P05AtanUp - q11EdgeS002G002082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1787691399110354756777127928776112162193496466574733974739980801873610799676304701321495507560206393219443104045478830450750496400955272803031143867574994501 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanH0) + ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P05AtanUp - q11EdgeS002G002082P05AtanDown)) = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P05AtanSeries.lo = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_facd8f751e4196df
  have hBridge52 : q11EdgeS002G002082P05AtanSeries.hi = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0bd573e86dc3f981
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanH0) - ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanP6) / (13 : Rat))) = q11EdgeS002G002082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanH0) + ((q11EdgeS002G002082P05AtanDown * q11EdgeS002G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P05AtanUp - q11EdgeS002G002082P05AtanDown)) = q11EdgeS002G002082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c7758d8bf326356 : q11EdgeS002G002082P05AtanShifted.lo = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cbf1c52cee9332e : q11EdgeS002G002082P05AtanShifted.hi = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanShifted_exact : atanS q11EdgeS002G002082P05AtanReduced = q11EdgeS002G002082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P05AtanReduced q11EdgeS002G002082P05AtanRatio q11EdgeS002G002082P05AtanIndex q11EdgeS002G002082P05AtanSeries q11EdgeS002G002082P05AtanShifted
    q11EdgeS002G002082P05AtanIndex_exact q11EdgeS002G002082P05AtanRatio_exact q11EdgeS002G002082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P05AtanSeries.lo = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_facd8f751e4196df
  have hBridge5 : q11EdgeS002G002082P05AtanSeries.hi = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0bd573e86dc3f981
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P05AtanSeries.lo) = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P05AtanSeries.hi) = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P05AtanShifted.lo = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c7758d8bf326356
  have hBridge17 : q11EdgeS002G002082P05AtanShifted.hi = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cbf1c52cee9332e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P05AtanSeries.lo) = q11EdgeS002G002082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P05AtanSeries.hi) = q11EdgeS002G002082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_198241bc9d646c74 : q11EdgeS002G002082P05AtanPositive.lo = N3.frac (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7070737ee616401 : q11EdgeS002G002082P05AtanPositive.hi = N3.frac (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P05AtanPositive_exact : atanP q11EdgeS002G002082P05AtanMagnitude = q11EdgeS002G002082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P05AtanMagnitude q11EdgeS002G002082P05AtanReduced q11EdgeS002G002082P05AtanShifted q11EdgeS002G002082P05AtanPositive
    q11EdgeS002G002082P05AtanReduced_exact q11EdgeS002G002082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P05AtanMagnitude = N3.frac (8038337773803053863) (763670345000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (763670345000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763670344999999999 rfl
  have hInt7 : (1 : Int) * 763670345000000000 < (8038337773803053863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7274667428803053862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P05AtanShifted.lo = N3.frac (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c7758d8bf326356
  have hBridge24 : q11EdgeS002G002082P05AtanShifted.hi = N3.frac (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cbf1c52cee9332e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1787691399127520182002833967602111191394672391409016885303499310844613085472975217675882268101993403523702747092463010640248025859979376082385824142431176261 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P05AtanShifted.hi) = N3.frac (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1787691399110205629595711761868988303908479238108500368018652005681587447366162571423632099285799768783517492545542469475309177644645198442732429521184012731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P05AtanShifted.lo) = N3.frac (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P05AtanPositive.lo = N3.frac (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_198241bc9d646c74
  have hBridge46 : q11EdgeS002G002082P05AtanPositive.hi = N3.frac (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7070737ee616401
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P05AtanShifted.hi) = q11EdgeS002G002082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P05AtanShifted.lo) = q11EdgeS002G002082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P05AtanValue_exact : atanI q11EdgeS002G002082P05AtanArgument = q11EdgeS002G002082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P05AtanArgument q11EdgeS002G002082P05AtanMagnitude q11EdgeS002G002082P05AtanPositive q11EdgeS002G002082P05AtanValue
    q11EdgeS002G002082P05AtanMagnitude_exact q11EdgeS002G002082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P05AtanArgument = N3.frac (8038337773803053863) (763670345000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (763670345000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763670344999999999 rfl
  have hInt7 : (0 : Int) * 763670345000000000 ≤ (8038337773803053863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8038337773803053863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P05AtanPositive.lo = N3.frac (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_198241bc9d646c74
  have hBridge10 : q11EdgeS002G002082P05AtanPositive.hi = N3.frac (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7070737ee616401
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1622963931681 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289958237039367312606309245064434501293441112082957027118831318555589913008687711165812624340578992743029996015388748867967766640365990377687376098192465742201263275114496 rfl
  have hInt13 : (531365700021780317084552114030181862515926391800381643462998620363165605008763177827131907366826294066986915401168612484070689581460527535223140792659682316640104241507471 : Int) * 1099511627776 < ((1622963931681 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70026821390031394753905915808610429887219632458082654136722538075001754127661325271484497995408196609659678512262480132545395764686274100064536805282734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P05AtanPositive.lo) = N3.frac (1622963931681) 1099511627776 := root129_rdn_cert (1622963931681 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1622963931683 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 293085662686018873066128595078541225983205207931609266843486121858292874726010008316040104785390146513184799684370673010726850890663507943775089918822207210190240871350271 rfl
  have hInt17 : (531365700022110565964966888522255668939655895363927252130835199407126022647730092126998011317440931757492974501978960364064325336135644673413675709857046825254754919306097 : Int) * 1099511627776 ≤ (1622963931683 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66899395743379834294086565794503705197455536609430414412067734772298792410339028121257017550597042839504874843280555989786311514388756533976822984652992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G002082P05AtanPositive.hi) = N3.frac (1622963931683) 1099511627776 := root129_rup_cert (1622963931683 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P05AtanValue.lo = N3.frac (1622963931681) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082P05AtanValue.hi = N3.frac (1622963931683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622963931681 : Int) * 1099511627776 = (1622963931681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P05AtanPositive.lo) = q11EdgeS002G002082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622963931683 : Int) * 1099511627776 = (1622963931683 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P05AtanPositive.hi) = q11EdgeS002G002082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P05 : EV := ⟨⟨((-728882107881 : Rat) / 1099511627776), ((-364441053939 : Rat) / 549755813888)⟩, ⟨((466167733721 : Rat) / 1099511627776), ((233083866861 : Rat) / 549755813888)⟩, ⟨((1622963931681 : Rat) / 1099511627776), ((1622963931683 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082P05AtU_exact : edge q11EdgeS002G002082P05U q11EdgeS002G002082Y = q11EdgeS002G002082P05 := by
  refine q11Edge082_exact q11EdgeS002G002082P05U q11EdgeS002G002082Y q11EdgeS002G002082P05LogArgument q11EdgeS002G002082P05AtanArgument q11EdgeS002G002082P05LogValue q11EdgeS002G002082P05AtanValue q11EdgeS002G002082P05
    q11EdgeS002G002082P05LogArgument_exact q11EdgeS002G002082P05AtanArgument_exact q11EdgeS002G002082P05LogValue_exact q11EdgeS002G002082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P05U = N3.frac (152728417702258023397) (100401465370407702500) := rfl
  have hBridge5 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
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
  have hInt17 : 0 < (100401465370407702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100401465370407702499 rfl
  have hInt18 : (0 : Int) * 100401465370407702500 ≤ (152728417702258023397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152728417702258023397 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P05LogValue.lo = N3.frac (466167733721) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G002082P05LogValue.hi = N3.frac (233083866861) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (466167733721 : Int) * (1099511627776 : Int) = (466167733721 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.lo) = N3.frac (466167733721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (233083866861 : Int) * (549755813888 : Int) = (233083866861 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.hi) = N3.frac (233083866861) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P05AtanValue.lo = N3.frac (1622963931681) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082P05AtanValue.hi = N3.frac (1622963931683) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((466167733721 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-633343894055 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.lo) - (1 : Rat)) = N3.frac (-633343894055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (152728417702258023397 : Int) * (-633343894055 : Int) * (22078515724102533551308668928000 : Int) = (-19345922160081338420924655840967 : Int) * 100401465370407702500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.lo) - (1 : Rat))) = N3.frac (-19345922160081338420924655840967) (22078515724102533551308668928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1622963931681 : Int) * (344976808189102086739197952 : Int) = (73589934646744775934234375 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.lo) = N3.frac (73589934646744775934234375) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19345922160081338420924655840967 : Int) * 344976808189102086739197952 + (73589934646744775934234375 : Int) * 22078515724102533551308668928000) * (22078515724102533551308668928000 : Int) = (-14636166342689672761133655840967 : Int) * 22078515724102533551308668928000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.lo)) = N3.frac (-14636166342689672761133655840967) (22078515724102533551308668928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((233083866861 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-316671947027 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.hi) - (1 : Rat)) = N3.frac (-316671947027) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100401465370407702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (152728417702258023397 : Int) * (-316671947027 : Int) * (55196289310256333878271672320000 : Int) = (-48364805400126981843460510590719 : Int) * 100401465370407702500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.hi) - (1 : Rat))) = N3.frac (-48364805400126981843460510590719) (55196289310256333878271672320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1622963931683 : Int) * (344976808189102086739197952 : Int) = (73589934646835461787703125 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.hi) = N3.frac (73589934646835461787703125) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48364805400126981843460510590719 : Int) * 344976808189102086739197952 + (73589934646835461787703125 : Int) * 55196289310256333878271672320000) * (55196289310256333878271672320000 : Int) = (-36590415856633307957428010590719 : Int) * 55196289310256333878271672320000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.hi)) = N3.frac (-36590415856633307957428010590719) (55196289310256333878271672320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22078515724102533551308668928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-728882107881 : Int) * 22078515724102533551308668928000 ≤ (-14636166342689672761133655840967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16630956231552913509612265668608 rfl
  have hInt80 : (-14636166342689672761133655840967 : Int) * 1099511627776 < ((-728882107881 : Int)+1) * 22078515724102533551308668928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5447559492549620041696403259391 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.lo))) = N3.frac (-728882107881) 1099511627776 := root129_rdn_cert (-728882107881 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55196289310256333878271672320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-728882107878 : Int)-1) * 55196289310256333878271672320000 < (-36590415856633307957428010590719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31101771594289883077163201069055 rfl
  have hInt84 : (-36590415856633307957428010590719 : Int) * 1099511627776 ≤ (-728882107878 : Int) * 55196289310256333878271672320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24094517715966450801108471250944 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.hi))) = N3.frac (-728882107878) 1099511627776 := root129_rup_cert (-728882107878 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P05.g.lo = N3.frac (-728882107881) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-728882107881 : Int) * 1099511627776 = (-728882107881 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.lo))) = q11EdgeS002G002082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P05.g.hi = N3.frac (-364441053939) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-728882107878 : Int) * 549755813888 = (-364441053939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P05AtanValue.hi))) = q11EdgeS002G002082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P05.l.lo = N3.frac (466167733721) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (466167733721 : Int) * 1099511627776 = (466167733721 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.lo) = q11EdgeS002G002082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P05.l.hi = N3.frac (233083866861) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (233083866861 : Int) * 549755813888 = (233083866861 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P05LogValue.hi) = q11EdgeS002G002082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P05.a.lo = N3.frac (1622963931681) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1622963931681 : Int) * 1099511627776 = (1622963931681 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082P05AtanValue.lo = q11EdgeS002G002082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P05.a.hi = N3.frac (1622963931683) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1622963931683 : Int) * 1099511627776 = (1622963931683 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082P05AtanValue.hi = q11EdgeS002G002082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P05_exact : edge (q11EdgeS002G002082X - pinnedEdge 5) q11EdgeS002G002082Y = q11EdgeS002G002082P05 := by
  rw [q11EdgeS002G002082P05U_exact]
  exact q11EdgeS002G002082P05AtU_exact

end Li2Lean.P0.Q11Data
end
