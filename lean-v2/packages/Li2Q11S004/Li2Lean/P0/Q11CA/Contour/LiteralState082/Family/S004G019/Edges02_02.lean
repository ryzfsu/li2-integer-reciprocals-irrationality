/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G019.Coordinates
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
def q11EdgeS004G019082P02U : Rat := ((362281955457664255349 : Rat) / 229218770443457005000)
def q11EdgeS004G019082P02LogArgument : Rat := ((161893446066735603516466425214154675111801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082P02AtanArgument : Rat := ((362281955457664255349 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082P02U_exact : q11EdgeS004G019082X - pinnedEdge 2 = q11EdgeS004G019082P02U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (16 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (362281955457664255349 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 2) = N3.frac (362281955457664255349) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P02U = N3.frac (362281955457664255349) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (362281955457664255349 : Int) * 229218770443457005000 = (362281955457664255349 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 2) = q11EdgeS004G019082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P02LogArgument_exact : q11EdgeS004G019082P02U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P02LogArgument := by
  have hBridge1 : q11EdgeS004G019082P02U = N3.frac (362281955457664255349) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (362281955457664255349 : Int) * (362281955457664255349 : Int) * (52541244723610238664621815283570025000000 : Int) = (131248215250229027532366425214154675111801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082P02U * q11EdgeS004G019082P02U) = N3.frac (131248215250229027532366425214154675111801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02U ^ 2) = (q11EdgeS004G019082P02U * q11EdgeS004G019082P02U) := pow_two q11EdgeS004G019082P02U
  have hBridge8 : (q11EdgeS004G019082P02U ^ 2) = N3.frac (131248215250229027532366425214154675111801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((131248215250229027532366425214154675111801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (161893446066735603516466425214154675111801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P02U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (161893446066735603516466425214154675111801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P02LogArgument = N3.frac (161893446066735603516466425214154675111801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161893446066735603516466425214154675111801 : Int) * 52541244723610238664621815283570025000000 = (161893446066735603516466425214154675111801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082P02U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P02AtanArgument_exact : q11EdgeS004G019082P02U / q11EdgeS004G019082Y = q11EdgeS004G019082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P02U = N3.frac (362281955457664255349) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (362281955457664255349 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (362281955457664255349 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P02U / q11EdgeS004G019082Y) = N3.frac (362281955457664255349) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P02AtanArgument = N3.frac (362281955457664255349) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (362281955457664255349 : Int) * 175057792790000000000 = (362281955457664255349 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P02U / q11EdgeS004G019082Y) = q11EdgeS004G019082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P02LogK : Int := 2
def q11EdgeS004G019082P02LogDown : Rat := ((211742850007 : Rat) / 274877906944)
def q11EdgeS004G019082P02LogUp : Rat := ((846971400029 : Rat) / 1099511627776)
def q11EdgeS004G019082P02LogY : Rat := ((-63135056937 : Rat) / 486620756951)
theorem q11EdgeS004G019082P02LogK_exact : logRed q11EdgeS004G019082P02LogArgument = q11EdgeS004G019082P02LogK := by
  have hBridge1 : q11EdgeS004G019082P02LogArgument = N3.frac (161893446066735603516466425214154675111801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1663868237219619250736208095173807871799 : Int) * 161893446066735603516466425214154675111801 + (5126817305936863161318871523082050065768 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P02LogArgument.num = (161893446066735603516466425214154675111801 : Int) ∧ q11EdgeS004G019082P02LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (-1663868237219619250736208095173807871799) (5126817305936863161318871523082050065768) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 161893446066735603516466425214154675111801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (161893446066735603516466425214154675111801 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 161893446066735603516466425214154675111801 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105082489447220477329243630567140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161893446066735603516466425214154675111801 : Int) * 1 * (105082489447220477329243630567140050000000 : Int) = (161893446066735603516466425214154675111801 : Int) * 52541244723610238664621815283570025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P02LogArgument / pow2z (1 : Int)) = N3.frac (161893446066735603516466425214154675111801) (105082489447220477329243630567140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (105082489447220477329243630567140050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105082489447220477329243630567140049999999 rfl
  have hInt41 : (4 : Int) * 105082489447220477329243630567140050000000 < (161893446066735603516466425214154675111801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65350380411324901232424753373903825335402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G019082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 161893446066735603516466425214154675111801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G019082P02LogArgument (1) he hBridge42
theorem q11EdgeS004G019082P02LogDown_exact : rdn (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK) = q11EdgeS004G019082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogArgument = N3.frac (161893446066735603516466425214154675111801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161893446066735603516466425214154675111801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (161893446066735603516466425214154675111801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK) = N3.frac (161893446066735603516466425214154675111801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210164978894440954658487261134280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (846971400028 : Int) * 210164978894440954658487261134280100000000 ≤ (161893446066735603516466425214154675111801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22801155523924631362528627116909496984576 rfl
  have hInt18 : (161893446066735603516466425214154675111801 : Int) * 1099511627776 < ((846971400028 : Int)+1) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187363823370516323295958634017370603015423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK)) = N3.frac (846971400028) 1099511627776 := root129_rdn_cert (846971400028 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P02LogDown = N3.frac (211742850007) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846971400028 : Int) * 274877906944 = (211742850007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK)) = q11EdgeS004G019082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P02LogUp_exact : rup (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK) = q11EdgeS004G019082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogArgument = N3.frac (161893446066735603516466425214154675111801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161893446066735603516466425214154675111801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (161893446066735603516466425214154675111801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK) = N3.frac (161893446066735603516466425214154675111801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210164978894440954658487261134280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((846971400029 : Int)-1) * 210164978894440954658487261134280100000000 < (161893446066735603516466425214154675111801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22801155523924631362528627116909496984575 rfl
  have hInt18 : (161893446066735603516466425214154675111801 : Int) * 1099511627776 ≤ (846971400029 : Int) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187363823370516323295958634017370603015424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK)) = N3.frac (846971400029) 1099511627776 := root129_rup_cert (846971400029 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P02LogUp = N3.frac (846971400029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846971400029 : Int) * 1099511627776 = (846971400029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P02LogArgument / pow2z q11EdgeS004G019082P02LogK)) = q11EdgeS004G019082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P02LogY_exact : logCoordinate q11EdgeS004G019082P02LogDown = q11EdgeS004G019082P02LogY := by
  have hBridge1 : q11EdgeS004G019082P02LogDown = N3.frac (211742850007) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((211742850007 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63135056937 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P02LogDown - (1 : Rat)) = N3.frac (-63135056937) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((211742850007 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (486620756951 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P02LogDown + (1 : Rat)) = N3.frac (486620756951) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-63135056937 : Int) * 274877906944 * (486620756951 : Int) = (-63135056937 : Int) * 274877906944 * (486620756951 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P02LogDown - (1 : Rat)) / (q11EdgeS004G019082P02LogDown + (1 : Rat))) = N3.frac (-63135056937) (486620756951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P02LogDown = ((q11EdgeS004G019082P02LogDown - (1 : Rat)) / (q11EdgeS004G019082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P02LogDown = N3.frac (-63135056937) (486620756951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt23 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-63135056937 : Int) * 486620756951 = (-63135056937 : Int) * 486620756951 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P02LogDown = q11EdgeS004G019082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P02LogH0 : Rat := ((41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916 : Rat) / 40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055)
def q11EdgeS004G019082P02LogH1 : Rat := ((174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207 : Rat) / 518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165)
def q11EdgeS004G019082P02LogH2 : Rat := ((147841224452444163109896046310431645499059956676336808132174934035877536 : Rat) / 730308691358759614831200173872490675949108332184136720115803159343106055)
def q11EdgeS004G019082P02LogH3 : Rat := ((89286019599654277854764179734381001813101923185 : Rat) / 616815395404079162131338855651769600555524520811)
def q11EdgeS004G019082P02LogH4 : Rat := ((2640671690781150449378132 : Rat) / 23443176348460857266823699)
def q11EdgeS004G019082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P02LogP1 : Rat := ((3986035414438231821969 : Rat) / 236799761095564214816401)
def q11EdgeS004G019082P02LogP2 : Rat := ((15888478325155766520012401550118269311036961 : Rat) / 56074126854916287466485350513797236414138592801)
def q11EdgeS004G019082P02LogP3 : Rat := ((63332037285605129219832949465751722793966276636545599779730796209 : Rat) / 13278339842886538451476366797681648653620151494257031274832784715329201)
def q11EdgeS004G019082P02LogP4 : Rat := ((252443743488944591578979704729257820162456086841192035958254008477312257425009108115521 : Rat) / 3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601)
def q11EdgeS004G019082P02LogP5 : Rat := ((1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849 : Rat) / 744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001)
def q11EdgeS004G019082P02LogP6 : Rat := ((4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681 : Rat) / 176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401)
theorem q11EdgeS004G019082P02LogH6_exact : hsum (q11EdgeS004G019082P02LogY ^ 2) 6 0 = q11EdgeS004G019082P02LogH6 := by
  have hBridge1 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt2 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge6 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge8 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P02LogH5_exact : hsum (q11EdgeS004G019082P02LogY ^ 2) 5 1 = q11EdgeS004G019082P02LogH5 := by
  have hBridge1 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt2 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge6 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge8 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3986035414438231821969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 236799761095564214816401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH6)) = q11EdgeS004G019082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 5 0 q11EdgeS004G019082P02LogH6 q11EdgeS004G019082P02LogH5 q11EdgeS004G019082P02LogH6_exact hBridge32
theorem q11EdgeS004G019082P02LogH4_exact : hsum (q11EdgeS004G019082P02LogY ^ 2) 4 2 = q11EdgeS004G019082P02LogH4 := by
  have hBridge1 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt2 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge6 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge8 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogH4 = N3.frac (2640671690781150449378132) (23443176348460857266823699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2604797372051206362980411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3986035414438231821969 : Int) * (1 : Int) * (2604797372051206362980411 : Int) = (3986035414438231821969 : Int) * 236799761095564214816401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH5) = N3.frac (3986035414438231821969) (2604797372051206362980411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2604797372051206362980411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23443176348460857266823699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2604797372051206362980411 + (3986035414438231821969 : Int) * 9) * (23443176348460857266823699 : Int) = (2640671690781150449378132 : Int) * 9 * 2604797372051206362980411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH5)) = N3.frac (2640671690781150449378132) (23443176348460857266823699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23443176348460857266823699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23443176348460857266823699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2640671690781150449378132 : Int) * 23443176348460857266823699 = (2640671690781150449378132 : Int) * 23443176348460857266823699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH5)) = q11EdgeS004G019082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 4 1 q11EdgeS004G019082P02LogH5 q11EdgeS004G019082P02LogH4 q11EdgeS004G019082P02LogH5_exact hBridge32
theorem q11EdgeS004G019082P02LogH3_exact : hsum (q11EdgeS004G019082P02LogY ^ 2) 3 3 = q11EdgeS004G019082P02LogH3 := by
  have hBridge1 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt2 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge6 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge8 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogH3 = N3.frac (89286019599654277854764179734381001813101923185) (616815395404079162131338855651769600555524520811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P02LogH4 = N3.frac (2640671690781150449378132) (23443176348460857266823699) := rfl
  have hInt19 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23443176348460857266823699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (616815395404079162131338855651769600555524520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3986035414438231821969 : Int) * (2640671690781150449378132 : Int) * (616815395404079162131338855651769600555524520811 : Int) = (1169534541928683264572914641271058876598420212 : Int) * 236799761095564214816401 * 23443176348460857266823699 := rfl
  have hBridge23 : ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH4) = N3.frac (1169534541928683264572914641271058876598420212) (616815395404079162131338855651769600555524520811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (616815395404079162131338855651769600555524520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (616815395404079162131338855651769600555524520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 616815395404079162131338855651769600555524520811 + (1169534541928683264572914641271058876598420212 : Int) * 7) * (616815395404079162131338855651769600555524520811 : Int) = (89286019599654277854764179734381001813101923185 : Int) * 7 * 616815395404079162131338855651769600555524520811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH4)) = N3.frac (89286019599654277854764179734381001813101923185) (616815395404079162131338855651769600555524520811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (616815395404079162131338855651769600555524520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (616815395404079162131338855651769600555524520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89286019599654277854764179734381001813101923185 : Int) * 616815395404079162131338855651769600555524520811 = (89286019599654277854764179734381001813101923185 : Int) * 616815395404079162131338855651769600555524520811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH4)) = q11EdgeS004G019082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 3 2 q11EdgeS004G019082P02LogH4 q11EdgeS004G019082P02LogH3 q11EdgeS004G019082P02LogH4_exact hBridge32
theorem q11EdgeS004G019082P02LogH2_exact : hsum (q11EdgeS004G019082P02LogY ^ 2) 2 4 = q11EdgeS004G019082P02LogH2 := by
  have hBridge1 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt2 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge6 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge8 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogH2 = N3.frac (147841224452444163109896046310431645499059956676336808132174934035877536) (730308691358759614831200173872490675949108332184136720115803159343106055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P02LogH3 = N3.frac (89286019599654277854764179734381001813101923185) (616815395404079162131338855651769600555524520811) := rfl
  have hInt19 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (616815395404079162131338855651769600555524520811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146061738271751922966240034774498135189821666436827344023160631868621211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3986035414438231821969 : Int) * (89286019599654277854764179734381001813101923185 : Int) * (146061738271751922966240034774498135189821666436827344023160631868621211 : Int) = (355897236138448028731202307186702061847658047901892821802860433451265 : Int) * 236799761095564214816401 * 616815395404079162131338855651769600555524520811 := rfl
  have hBridge23 : ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH3) = N3.frac (355897236138448028731202307186702061847658047901892821802860433451265) (146061738271751922966240034774498135189821666436827344023160631868621211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146061738271751922966240034774498135189821666436827344023160631868621211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (730308691358759614831200173872490675949108332184136720115803159343106055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146061738271751922966240034774498135189821666436827344023160631868621211 + (355897236138448028731202307186702061847658047901892821802860433451265 : Int) * 5) * (730308691358759614831200173872490675949108332184136720115803159343106055 : Int) = (147841224452444163109896046310431645499059956676336808132174934035877536 : Int) * 5 * 146061738271751922966240034774498135189821666436827344023160631868621211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH3)) = N3.frac (147841224452444163109896046310431645499059956676336808132174934035877536) (730308691358759614831200173872490675949108332184136720115803159343106055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (730308691358759614831200173872490675949108332184136720115803159343106055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (730308691358759614831200173872490675949108332184136720115803159343106055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147841224452444163109896046310431645499059956676336808132174934035877536 : Int) * 730308691358759614831200173872490675949108332184136720115803159343106055 = (147841224452444163109896046310431645499059956676336808132174934035877536 : Int) * 730308691358759614831200173872490675949108332184136720115803159343106055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH3)) = q11EdgeS004G019082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 2 3 q11EdgeS004G019082P02LogH3 q11EdgeS004G019082P02LogH2 q11EdgeS004G019082P02LogH3_exact hBridge32
theorem q11EdgeS004G019082P02LogH1_exact : hsum (q11EdgeS004G019082P02LogY ^ 2) 1 5 = q11EdgeS004G019082P02LogH1 := by
  have hBridge1 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt2 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge6 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge8 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogH1 = N3.frac (174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207) (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P02LogH2 = N3.frac (147841224452444163109896046310431645499059956676336808132174934035877536) (730308691358759614831200173872490675949108332184136720115803159343106055) := rfl
  have hInt19 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (730308691358759614831200173872490675949108332184136720115803159343106055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172936923639768418711773457056433332140071862043392685416302000885358551162255356555586896408055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3986035414438231821969 : Int) * (147841224452444163109896046310431645499059956676336808132174934035877536 : Int) * (172936923639768418711773457056433332140071862043392685416302000885358551162255356555586896408055 : Int) = (589300356381353922167560494446853738134356751199072016097613764966582802176234907015038388384 : Int) * 236799761095564214816401 * 730308691358759614831200173872490675949108332184136720115803159343106055 := rfl
  have hBridge23 : ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH2) = N3.frac (589300356381353922167560494446853738134356751199072016097613764966582802176234907015038388384) (172936923639768418711773457056433332140071862043392685416302000885358551162255356555586896408055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172936923639768418711773457056433332140071862043392685416302000885358551162255356555586896408055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172936923639768418711773457056433332140071862043392685416302000885358551162255356555586896408055 + (589300356381353922167560494446853738134356751199072016097613764966582802176234907015038388384 : Int) * 3) * (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 : Int) = (174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207 : Int) * 3 * 172936923639768418711773457056433332140071862043392685416302000885358551162255356555586896408055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH2)) = N3.frac (174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207) (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207 : Int) * 518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 = (174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207 : Int) * 518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH2)) = q11EdgeS004G019082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 1 4 q11EdgeS004G019082P02LogH2 q11EdgeS004G019082P02LogH1 q11EdgeS004G019082P02LogH2_exact hBridge32
theorem q11EdgeS004G019082P02LogH0_exact : hsum (q11EdgeS004G019082P02LogY ^ 2) 0 6 = q11EdgeS004G019082P02LogH0 := by
  have hBridge1 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt2 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge6 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge8 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P02LogH0 = N3.frac (41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916) (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P02LogH1 = N3.frac (174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207) (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165) := rfl
  have hInt19 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3986035414438231821969 : Int) * (174704824708912480478276138539773893354474932296989901464594842180258299568784061276632011573207 : Int) * (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) = (232126539454316200750651277427755694393393102656362121192697771608491244327882934703487764996015580702791332544794861 : Int) * 236799761095564214816401 * 518810770919305256135320371169299996420215586130178056248906002656075653486766069666760689224165 := rfl
  have hBridge23 : ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH1) = N3.frac (232126539454316200750651277427755694393393102656362121192697771608491244327882934703487764996015580702791332544794861) (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 + (232126539454316200750651277427755694393393102656362121192697771608491244327882934703487764996015580702791332544794861 : Int) * 1) * (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) = (41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916 : Int) * 1 * 40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH1)) = N3.frac (41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916) (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916 : Int) * 40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 = (41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916 : Int) * 40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P02LogY ^ 2) * q11EdgeS004G019082P02LogH1)) = q11EdgeS004G019082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 0 5 q11EdgeS004G019082P02LogH1 q11EdgeS004G019082P02LogH0 q11EdgeS004G019082P02LogH1_exact hBridge32
theorem q11EdgeS004G019082P02LogP0_exact : (q11EdgeS004G019082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P02LogP0 := by
  have hBridge1 : q11EdgeS004G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P02LogP1_exact : (q11EdgeS004G019082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P02LogP1 := by
  have hBridge1 : q11EdgeS004G019082P02LogP1 = N3.frac (3986035414438231821969) (236799761095564214816401) := rfl
  have hBridge2 : q11EdgeS004G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt4 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge8 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge10 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3986035414438231821969 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 1 * 236799761095564214816401 := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogP0 * (q11EdgeS004G019082P02LogY ^ 2)) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3986035414438231821969 : Int) * 236799761095564214816401 = (3986035414438231821969 : Int) * 236799761095564214816401 := rfl
  have hBridge19 : (q11EdgeS004G019082P02LogP0 * (q11EdgeS004G019082P02LogY ^ 2)) = q11EdgeS004G019082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 0 q11EdgeS004G019082P02LogP0 q11EdgeS004G019082P02LogP1 q11EdgeS004G019082P02LogP0_exact hBridge19
theorem q11EdgeS004G019082P02LogP2_exact : (q11EdgeS004G019082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P02LogP2 := by
  have hBridge1 : q11EdgeS004G019082P02LogP2 = N3.frac (15888478325155766520012401550118269311036961) (56074126854916287466485350513797236414138592801) := rfl
  have hBridge2 : q11EdgeS004G019082P02LogP1 = N3.frac (3986035414438231821969) (236799761095564214816401) := rfl
  have hBridge3 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt4 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge8 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge10 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge9.trans hBridge8
  have hInt11 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56074126854916287466485350513797236414138592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3986035414438231821969 : Int) * (3986035414438231821969 : Int) * (56074126854916287466485350513797236414138592801 : Int) = (15888478325155766520012401550118269311036961 : Int) * 236799761095564214816401 * 236799761095564214816401 := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogP1 * (q11EdgeS004G019082P02LogY ^ 2)) = N3.frac (15888478325155766520012401550118269311036961) (56074126854916287466485350513797236414138592801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56074126854916287466485350513797236414138592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56074126854916287466485350513797236414138592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15888478325155766520012401550118269311036961 : Int) * 56074126854916287466485350513797236414138592801 = (15888478325155766520012401550118269311036961 : Int) * 56074126854916287466485350513797236414138592801 := rfl
  have hBridge19 : (q11EdgeS004G019082P02LogP1 * (q11EdgeS004G019082P02LogY ^ 2)) = q11EdgeS004G019082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 1 q11EdgeS004G019082P02LogP1 q11EdgeS004G019082P02LogP2 q11EdgeS004G019082P02LogP1_exact hBridge19
theorem q11EdgeS004G019082P02LogP3_exact : (q11EdgeS004G019082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P02LogP3 := by
  have hBridge1 : q11EdgeS004G019082P02LogP3 = N3.frac (63332037285605129219832949465751722793966276636545599779730796209) (13278339842886538451476366797681648653620151494257031274832784715329201) := rfl
  have hBridge2 : q11EdgeS004G019082P02LogP2 = N3.frac (15888478325155766520012401550118269311036961) (56074126854916287466485350513797236414138592801) := rfl
  have hBridge3 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt4 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge8 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge10 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge9.trans hBridge8
  have hInt11 : (56074126854916287466485350513797236414138592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13278339842886538451476366797681648653620151494257031274832784715329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15888478325155766520012401550118269311036961 : Int) * (3986035414438231821969 : Int) * (13278339842886538451476366797681648653620151494257031274832784715329201 : Int) = (63332037285605129219832949465751722793966276636545599779730796209 : Int) * 56074126854916287466485350513797236414138592801 * 236799761095564214816401 := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogP2 * (q11EdgeS004G019082P02LogY ^ 2)) = N3.frac (63332037285605129219832949465751722793966276636545599779730796209) (13278339842886538451476366797681648653620151494257031274832784715329201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13278339842886538451476366797681648653620151494257031274832784715329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13278339842886538451476366797681648653620151494257031274832784715329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63332037285605129219832949465751722793966276636545599779730796209 : Int) * 13278339842886538451476366797681648653620151494257031274832784715329201 = (63332037285605129219832949465751722793966276636545599779730796209 : Int) * 13278339842886538451476366797681648653620151494257031274832784715329201 := rfl
  have hBridge19 : (q11EdgeS004G019082P02LogP2 * (q11EdgeS004G019082P02LogY ^ 2)) = q11EdgeS004G019082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 2 q11EdgeS004G019082P02LogP2 q11EdgeS004G019082P02LogP3 q11EdgeS004G019082P02LogP2_exact hBridge19
theorem q11EdgeS004G019082P02LogP4_exact : (q11EdgeS004G019082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P02LogP4 := by
  have hBridge1 : q11EdgeS004G019082P02LogP4 = N3.frac (252443743488944591578979704729257820162456086841192035958254008477312257425009108115521) (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601) := rfl
  have hBridge2 : q11EdgeS004G019082P02LogP3 = N3.frac (63332037285605129219832949465751722793966276636545599779730796209) (13278339842886538451476366797681648653620151494257031274832784715329201) := rfl
  have hBridge3 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt4 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge8 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge10 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge9.trans hBridge8
  have hInt11 : (13278339842886538451476366797681648653620151494257031274832784715329201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63332037285605129219832949465751722793966276636545599779730796209 : Int) * (3986035414438231821969 : Int) * (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 : Int) = (252443743488944591578979704729257820162456086841192035958254008477312257425009108115521 : Int) * 13278339842886538451476366797681648653620151494257031274832784715329201 * 236799761095564214816401 := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogP3 * (q11EdgeS004G019082P02LogY ^ 2)) = N3.frac (252443743488944591578979704729257820162456086841192035958254008477312257425009108115521) (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252443743488944591578979704729257820162456086841192035958254008477312257425009108115521 : Int) * 3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 = (252443743488944591578979704729257820162456086841192035958254008477312257425009108115521 : Int) * 3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 := rfl
  have hBridge19 : (q11EdgeS004G019082P02LogP3 * (q11EdgeS004G019082P02LogY ^ 2)) = q11EdgeS004G019082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 3 q11EdgeS004G019082P02LogP3 q11EdgeS004G019082P02LogP4 q11EdgeS004G019082P02LogP3_exact hBridge19
theorem q11EdgeS004G019082P02LogP5_exact : (q11EdgeS004G019082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P02LogP5 := by
  have hBridge1 : q11EdgeS004G019082P02LogP5 = N3.frac (1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849) (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001) := rfl
  have hBridge2 : q11EdgeS004G019082P02LogP4 = N3.frac (252443743488944591578979704729257820162456086841192035958254008477312257425009108115521) (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601) := rfl
  have hBridge3 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt4 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge8 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge10 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge9.trans hBridge8
  have hInt11 : (3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (252443743488944591578979704729257820162456086841192035958254008477312257425009108115521 : Int) * (3986035414438231821969 : Int) * (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 : Int) = (1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849 : Int) * 3144307702541243976577699219207878766183124764425321553023672743370155475677370119192489025601 * 236799761095564214816401 := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogP4 * (q11EdgeS004G019082P02LogY ^ 2)) = N3.frac (1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849) (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849 : Int) * 744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 = (1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849 : Int) * 744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 := rfl
  have hBridge19 : (q11EdgeS004G019082P02LogP4 * (q11EdgeS004G019082P02LogY ^ 2)) = q11EdgeS004G019082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 4 q11EdgeS004G019082P02LogP4 q11EdgeS004G019082P02LogP5 q11EdgeS004G019082P02LogP4_exact hBridge19
theorem q11EdgeS004G019082P02LogP6_exact : (q11EdgeS004G019082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P02LogP6 := by
  have hBridge1 : q11EdgeS004G019082P02LogP6 = N3.frac (4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681) (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401) := rfl
  have hBridge2 : q11EdgeS004G019082P02LogP5 = N3.frac (1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849) (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001) := rfl
  have hBridge3 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hInt4 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge8 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge10 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge9.trans hBridge8
  have hInt11 : (744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1006249701700293941171414350214629803669569495759785323810731575275821090591480876192519598896578471957680849 : Int) * (3986035414438231821969 : Int) * (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 : Int) = (4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681 : Int) * 744571312772708963030804508904568660683163683607208976871064789685830701496714627784365207783636852475052675603682001 * 236799761095564214816401 := rfl
  have hBridge15 : (q11EdgeS004G019082P02LogP5 * (q11EdgeS004G019082P02LogY ^ 2)) = N3.frac (4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681) (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681 : Int) * 176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 = (4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681 : Int) * 176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 := rfl
  have hBridge19 : (q11EdgeS004G019082P02LogP5 * (q11EdgeS004G019082P02LogY ^ 2)) = q11EdgeS004G019082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02LogY ^ 2) 5 q11EdgeS004G019082P02LogP5 q11EdgeS004G019082P02LogP6 q11EdgeS004G019082P02LogP5_exact hBridge19
def q11EdgeS004G019082P02LogPositive : QI := ⟨((1237324309147 : Rat) / 1099511627776), ((618662154581 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P02LogPositive_exact : logPos q11EdgeS004G019082P02LogArgument q11EdgeS004G019082P02LogK = q11EdgeS004G019082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P02LogArgument q11EdgeS004G019082P02LogK q11EdgeS004G019082P02LogDown q11EdgeS004G019082P02LogUp q11EdgeS004G019082P02LogY q11EdgeS004G019082P02LogH0 q11EdgeS004G019082P02LogP6 q11EdgeS004G019082P02LogPositive
    q11EdgeS004G019082P02LogDown_exact q11EdgeS004G019082P02LogUp_exact q11EdgeS004G019082P02LogY_exact q11EdgeS004G019082P02LogH0_exact q11EdgeS004G019082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P02LogDown = N3.frac (211742850007) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G019082P02LogUp = N3.frac (846971400029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P02LogY = N3.frac (-63135056937) (486620756951) := rfl
  have hBridge7 : q11EdgeS004G019082P02LogH0 = N3.frac (41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916) (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055) := rfl
  have hBridge8 : q11EdgeS004G019082P02LogP6 = N3.frac (4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681) (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (211742850007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211742850006 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (486620756951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486620756950 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-63135056937 : Int) * 1 < (0 : Int) * 486620756951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63135056936 rfl
  have hBridge16 : q11EdgeS004G019082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082P02LogY) = N3.frac (63135056937) (486620756951) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-63135056937) (486620756951))
  have hInt18 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-63135056937 : Int) * (41183548741953309167444899267179032031967395701052855849101261204329179826647187462843574193096042466830688490747304916 : Int) * (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 : Int) = (-2600125694690936894882197782043577762710808331713581084879461606413831959245881970277541628605702473452725451802241693550960002292 : Int) * 486620756951 * 40951422202498992966694247989751276337574002598396493727908563432720688582319304528140086428100026886127897158202510055 := rfl
  have hBridge22 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0) = N3.frac (-2600125694690936894882197782043577762710808331713581084879461606413831959245881970277541628605702473452725451802241693550960002292) (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2600125694690936894882197782043577762710808331713581084879461606413831959245881970277541628605702473452725451802241693550960002292 : Int) * (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 : Int) = (-5200251389381873789764395564087155525421616663427162169758923212827663918491763940555083257211404946905450903604483387101920004584 : Int) * 1 * 19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) = N3.frac (-5200251389381873789764395564087155525421616663427162169758923212827663918491763940555083257211404946905450903604483387101920004584) (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85798202498691493643881262815601674368655639801148827989662301439544358118272432279835560741285053672040778598408764434712704576168399834652335147935351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63135056937 : Int) * (4010946946745278303850772815445713511161960629293591339915708834711313221373665529449513871334505492086510439189782938721088771681 : Int) * (85798202498691493643881262815601674368655639801148827989662301439544358118272432279835560741285053672040778598408764434712704576168399834652335147935351 : Int) = (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097 : Int) * 486620756951 * 176314308983188102648193200368070491466296193943484703207785795082156477096800249434445668259015287785458209913343702106950086347033803298401 := rfl
  have hBridge32 : ((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) = N3.frac (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097) (85798202498691493643881262815601674368655639801148827989662301439544358118272432279835560741285053672040778598408764434712704576168399834652335147935351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (486620756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-63135056937 : Int) * (-63135056937 : Int) * (236799761095564214816401 : Int) = (3986035414438231821969 : Int) * 486620756951 * 486620756951 := rfl
  have hBridge37 : (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) = N3.frac (3986035414438231821969) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082P02LogY ^ 2) = (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogY) := pow_two q11EdgeS004G019082P02LogY
  have hBridge39 : (q11EdgeS004G019082P02LogY ^ 2) = N3.frac (3986035414438231821969) (236799761095564214816401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 236799761095564214816401 - (3986035414438231821969 : Int) * 1) * (236799761095564214816401 : Int) = (232813725681125982994432 : Int) * 1 * 236799761095564214816401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2)) = N3.frac (232813725681125982994432) (236799761095564214816401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (85798202498691493643881262815601674368655639801148827989662301439544358118272432279835560741285053672040778598408764434712704576168399834652335147935351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (236799761095564214816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (84353966777875416332645521973487452728250245236896183660661850198315710619820860595741645054598381328640159899493891786744603027143618036981601593720832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (232813725681125982994432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097 : Int) * 236799761095564214816401 * (84353966777875416332645521973487452728250245236896183660661850198315710619820860595741645054598381328640159899493891786744603027143618036981601593720832 : Int) = (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097 : Int) * 85798202498691493643881262815601674368655639801148827989662301439544358118272432279835560741285053672040778598408764434712704576168399834652335147935351 * (232813725681125982994432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))) = N3.frac (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097) (84353966777875416332645521973487452728250245236896183660661850198315710619820860595741645054598381328640159899493891786744603027143618036981601593720832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (84353966777875416332645521973487452728250245236896183660661850198315710619820860595741645054598381328640159899493891786744603027143618036981601593720832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097 : Int) * (42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 : Int) = (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097 : Int) * 1 * 84353966777875416332645521973487452728250245236896183660661850198315710619820860595741645054598381328640159899493891786744603027143618036981601593720832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2)))) = N3.frac (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097) (42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G019082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((846971400029 : Int) * 274877906944 - (211742850007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G019082P02LogUp - q11EdgeS004G019082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (846971400028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (211742850007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (846971400028 : Int) = (1 : Int) * 1099511627776 * (211742850007 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082P02LogUp - q11EdgeS004G019082P02LogDown) / q11EdgeS004G019082P02LogDown) = N3.frac (1) (846971400028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5200251389381873789764395564087155525421616663427162169758923212827663918491763940555083257211404946905450903604483387101920004584 : Int) * 42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 - (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097 : Int) * 19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305) * (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) = (-605344950234150636954875395564093061171020891035984905455303020844849975548165225744729528976926814852569429987189485214577745476622059791078130794298479 : Int) * 19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 * 42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) = N3.frac (-605344950234150636954875395564093061171020891035984905455303020844849975548165225744729528976926814852569429987189485214577745476622059791078130794298479) (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-605344950234150636954875395564093061171020891035984905455303020844849975548165225744729528976926814852569429987189485214577745476622059791078130794298479 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880) * (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 : Int) = (248955663016137077504249875511699052250541863388565037434371577494315190295114603088963517807798459007596949659127517487946774958864551661253492273799030434153512756417 : Int) * 2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) + ((q11EdgeS004G019082P02LogK : Rat) * L2.lo)) = N3.frac (248955663016137077504249875511699052250541863388565037434371577494315190295114603088963517807798459007596949659127517487946774958864551661253492273799030434153512756417) (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5200251389381873789764395564087155525421616663427162169758923212827663918491763940555083257211404946905450903604483387101920004584 : Int) * 42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 + (253231363854049452549529328054616915559800569359003239334788398060212682189467258554189308533675296415621039507891821984827121562711328201097 : Int) * 19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305) * (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) = (-605344950206295186930929955783644835085013030324406842825812664518023251761541830703888130535965990913865147381471170868709645058291076419179884692177809 : Int) * 19927812070400047561267980088950476181608636147410542636699188971745540439286163044663410737808596920071008796522387241512288642305 * 42176983388937708166322760986743726364125122618448091830330925099157855309910430297870822527299190664320079949746945893372301513571809018490800796860416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) = N3.frac (-605344950206295186930929955783644835085013030324406842825812664518023251761541830703888130535965990913865147381471170868709645058291076419179884692177809) (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (846971400028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-605344950206295186930929955783644835085013030324406842825812664518023251761541830703888130535965990913865147381471170868709645058291076419179884692177809 : Int) * 846971400028 + (1 : Int) * 2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880) * (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) = (-605344950203556329294987483658445138100244343407170489260235329615295679728793959848829585132377090547570646438131928987788301962798502553553893746344849 : Int) * 2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 * 846971400028 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) + ((q11EdgeS004G019082P02LogUp - q11EdgeS004G019082P02LogDown) / q11EdgeS004G019082P02LogDown)) = N3.frac (-605344950203556329294987483658445138100244343407170489260235329615295679728793959848829585132377090547570646438131928987788301962798502553553893746344849) (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-605344950203556329294987483658445138100244343407170489260235329615295679728793959848829585132377090547570646438131928987788301962798502553553893746344849 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880) * (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 : Int) = (248955663019054778049038939926527454862185850218070597936912304605901149340592247785848370019620956531645237434840528962543242197128227473573742805419678722120621300543 : Int) * 2319734086391573949147751854270904950026881744014645050668200880453682042045073666382895239001455486537604397236082024135476583246449496016994043827322880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) + ((q11EdgeS004G019082P02LogUp - q11EdgeS004G019082P02LogDown) / q11EdgeS004G019082P02LogDown)) + ((q11EdgeS004G019082P02LogK : Rat) * L2.hi)) = N3.frac (248955663019054778049038939926527454862185850218070597936912304605901149340592247785848370019620956531645237434840528962543242197128227473573742805419678722120621300543) (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1237324309147 : Int) * 221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 ≤ (248955663016137077504249875511699052250541863388565037434371577494315190295114603088963517807798459007596949659127517487946774958864551661253492273799030434153512756417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37938929235172558115898276585513242774529039919223645302471205980743730499160969314971964973692615872669258127468217439993053753093778383830921010692795476436259438592 rfl
  have hInt115 : (248955663016137077504249875511699052250541863388565037434371577494315190295114603088963517807798459007596949659127517487946774958864551661253492273799030434153512756417 : Int) * 1099511627776 < ((1237324309147 : Int)+1) * 221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183288152673203558555449518354567871997016536559223796816001930964378229382151750638841133838549461624584579194393242686452390663567436064811241677307204523563740561407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) + ((q11EdgeS004G019082P02LogK : Rat) * L2.lo))) = N3.frac (1237324309147) 1099511627776 := root129_rdn_cert (1237324309147 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1237324309162 : Int)-1) * 221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 < (248955663019054778049038939926527454862185850218070597936912304605901149340592247785848370019620956531645237434840528962543242197128227473573742805419678722120621300543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148805457881853134029123014670947166284855182612766905838339907788232624251220861819736785846366128411011181077935541552106256217234513533189001813795904776492042682367 rfl
  have hInt119 : (248955663019054778049038939926527454862185850218070597936912304605901149340592247785848370019620956531645237434840528962543242197128227473573742805419678722120621300543 : Int) * 1099511627776 ≤ (1237324309162 : Int) * 221227081908376116671347794940081114771545576478447442118473136945121959881312719953813098812242077497253837321861460126445444416661214448642162688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72421624026522982642224780269133948486690393865680536280133229156889335630091858134076312965875949086242656243925918574339188199426700915453160874204095223507957317632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) + ((q11EdgeS004G019082P02LogUp - q11EdgeS004G019082P02LogDown) / q11EdgeS004G019082P02LogDown)) + ((q11EdgeS004G019082P02LogK : Rat) * L2.hi))) = N3.frac (1237324309162) 1099511627776 := root129_rup_cert (1237324309162 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082P02LogPositive.lo = N3.frac (1237324309147) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G019082P02LogPositive.hi = N3.frac (618662154581) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1237324309147 : Int) * 1099511627776 = (1237324309147 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) + ((q11EdgeS004G019082P02LogK : Rat) * L2.lo))) = q11EdgeS004G019082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1237324309162 : Int) * 549755813888 = (618662154581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082P02LogY * q11EdgeS004G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P02LogY) * q11EdgeS004G019082P02LogP6) / ((1 : Rat) - (q11EdgeS004G019082P02LogY ^ 2))))) + ((q11EdgeS004G019082P02LogUp - q11EdgeS004G019082P02LogDown) / q11EdgeS004G019082P02LogDown)) + ((q11EdgeS004G019082P02LogK : Rat) * L2.hi))) = q11EdgeS004G019082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082P02LogValue : QI := ⟨((1237324309147 : Rat) / 1099511627776), ((618662154581 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P02LogValue_exact : logI q11EdgeS004G019082P02LogArgument = q11EdgeS004G019082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P02LogArgument q11EdgeS004G019082P02LogK q11EdgeS004G019082P02LogPositive q11EdgeS004G019082P02LogValue q11EdgeS004G019082P02LogK_exact q11EdgeS004G019082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P02LogArgument = N3.frac (161893446066735603516466425214154675111801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (161893446066735603516466425214154675111801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161893446066735603516466425214154675111800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P02LogPositive.lo = N3.frac (1237324309147) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G019082P02LogPositive.hi = N3.frac (618662154581) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G019082P02LogValue.lo = N3.frac (1237324309147) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G019082P02LogValue.hi = N3.frac (618662154581) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1237324309147 : Int) * 1099511627776 = (1237324309147 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G019082P02LogPositive.lo = q11EdgeS004G019082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (618662154581 : Int) * 549755813888 = (618662154581 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G019082P02LogPositive.hi = q11EdgeS004G019082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P02AtanMagnitude : Rat := ((362281955457664255349 : Rat) / 175057792790000000000)
def q11EdgeS004G019082P02AtanReduced : Rat := ((175057792790000000000 : Rat) / 362281955457664255349)
def q11EdgeS004G019082P02AtanRatio : Rat := ((-12166369877664255349 : Rat) / 899621703705328510698)
def q11EdgeS004G019082P02AtanDown : Rat := ((-232338373 : Rat) / 17179869184)
def q11EdgeS004G019082P02AtanUp : Rat := ((-14869655871 : Rat) / 1099511627776)
def q11EdgeS004G019082P02AtanIndex : Nat := 2
theorem q11EdgeS004G019082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P02AtanArgument = q11EdgeS004G019082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P02AtanArgument = N3.frac (362281955457664255349) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (362281955457664255349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362281955457664255349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P02AtanMagnitude = N3.frac (362281955457664255349) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (362281955457664255349 : Int) * 175057792790000000000 = (362281955457664255349 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082P02AtanArgument = q11EdgeS004G019082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P02AtanMagnitude = q11EdgeS004G019082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P02AtanMagnitude = N3.frac (362281955457664255349) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (362281955457664255349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187224162667664255348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (362281955457664255349 : Int) = (175057792790000000000 : Int) * 1 * (362281955457664255349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P02AtanMagnitude) = N3.frac (175057792790000000000) (362281955457664255349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P02AtanReduced = N3.frac (175057792790000000000) (362281955457664255349) := rfl
  have hInt14 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 362281955457664255349 = (175057792790000000000 : Int) * 362281955457664255349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P02AtanMagnitude) = q11EdgeS004G019082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P02AtanIndex_exact : atIdx q11EdgeS004G019082P02AtanReduced = q11EdgeS004G019082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P02AtanReduced = N3.frac (175057792790000000000) (362281955457664255349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (362281955457664255349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362281955457664255348 rfl
  have hInt12 : (1 : Int) * 362281955457664255349 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1038180386862335744651 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (362281955457664255349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362281955457664255348 rfl
  have hInt24 : (3 : Int) * 362281955457664255349 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313616475947007233953 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (362281955457664255349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362281955457664255348 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (175057792790000000000 : Int) * 8 < (5 : Int) * 362281955457664255349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410947434968321276744 rfl
  have hBridge37 : q11EdgeS004G019082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G019082P02AtanIndex]
theorem q11EdgeS004G019082P02AtanRatio_exact : (q11EdgeS004G019082P02AtanReduced - (q11EdgeS004G019082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P02AtanReduced * ((q11EdgeS004G019082P02AtanIndex : Rat) / 4)) = q11EdgeS004G019082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P02AtanReduced = N3.frac (175057792790000000000) (362281955457664255349) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G019082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (724563910915328510698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 2 - (1 : Int) * 362281955457664255349) * (724563910915328510698 : Int) = (-12166369877664255349 : Int) * 362281955457664255349 * 2 := rfl
  have hBridge16 : (q11EdgeS004G019082P02AtanReduced - ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12166369877664255349) (724563910915328510698) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (362281955457664255349 : Int) = (87528896395000000000 : Int) * 362281955457664255349 * 2 := rfl
  have hBridge22 : (q11EdgeS004G019082P02AtanReduced * ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (87528896395000000000) (362281955457664255349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 362281955457664255349 + (87528896395000000000 : Int) * 1) * (362281955457664255349 : Int) = (449810851852664255349 : Int) * 1 * 362281955457664255349 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P02AtanReduced * ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (449810851852664255349) (362281955457664255349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (724563910915328510698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (362281955457664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (899621703705328510698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449810851852664255349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-12166369877664255349 : Int) * 362281955457664255349 * (899621703705328510698 : Int) = (-12166369877664255349 : Int) * 724563910915328510698 * (449810851852664255349 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P02AtanReduced - ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P02AtanReduced * ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12166369877664255349) (899621703705328510698) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P02AtanRatio = N3.frac (-12166369877664255349) (899621703705328510698) := rfl
  have hInt35 : (899621703705328510698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (899621703705328510698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12166369877664255349 : Int) * 899621703705328510698 = (-12166369877664255349 : Int) * 899621703705328510698 := rfl
  have hBridge38 : ((q11EdgeS004G019082P02AtanReduced - ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P02AtanReduced * ((q11EdgeS004G019082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P02AtanDown_exact : rdn q11EdgeS004G019082P02AtanRatio = q11EdgeS004G019082P02AtanDown := by
  have hBridge1 : q11EdgeS004G019082P02AtanRatio = N3.frac (-12166369877664255349) (899621703705328510698) := rfl
  have hInt2 : 0 < (899621703705328510698 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14869655872 : Int) * 899621703705328510698 ≤ (-12166369877664255349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 765062863199625544832 rfl
  have hInt4 : (-12166369877664255349 : Int) * 1099511627776 < ((-14869655872 : Int)+1) * 899621703705328510698 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134558840505702965865 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P02AtanRatio) = N3.frac (-14869655872) 1099511627776 := root129_rdn_cert (-14869655872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14869655872 : Int) * 17179869184 = (-232338373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P02AtanRatio) = q11EdgeS004G019082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P02AtanUp_exact : rup q11EdgeS004G019082P02AtanRatio = q11EdgeS004G019082P02AtanUp := by
  have hBridge1 : q11EdgeS004G019082P02AtanRatio = N3.frac (-12166369877664255349) (899621703705328510698) := rfl
  have hInt2 : 0 < (899621703705328510698 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14869655871 : Int)-1) * 899621703705328510698 < (-12166369877664255349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765062863199625544831 rfl
  have hInt4 : (-12166369877664255349 : Int) * 1099511627776 ≤ (-14869655871 : Int) * 899621703705328510698 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134558840505702965866 rfl
  have hBridge5 : (rup q11EdgeS004G019082P02AtanRatio) = N3.frac (-14869655871) 1099511627776 := root129_rup_cert (-14869655871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P02AtanUp = N3.frac (-14869655871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14869655871 : Int) * 1099511627776 = (-14869655871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P02AtanRatio) = q11EdgeS004G019082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P02AtanH0 : Rat := ((7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS004G019082P02AtanH1 : Rat := ((8763813970768924267374508556263000870191275329160814097993088791025482142196740943323 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS004G019082P02AtanH2 : Rat := ((17815401668545456545796346997131697716073799600052213217397530733 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS004G019082P02AtanH3 : Rat := ((8622889694918118577294276783156625509115599 : Rat) / (693 * 2 ^ 136))
def q11EdgeS004G019082P02AtanH4 : Rat := ((3246141126896766500255 : Rat) / (99 * 2 ^ 68))
def q11EdgeS004G019082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P02AtanP1 : Rat := ((53981119568287129 : Rat) / (1 * 2 ^ 68))
def q11EdgeS004G019082P02AtanP2 : Rat := ((2913961269845711596384962987062641 : Rat) / (1 * 2 ^ 136))
def q11EdgeS004G019082P02AtanP3 : Rat := ((157298891724899153381950372886841278964371397047689 : Rat) / (1 * 2 ^ 204))
def q11EdgeS004G019082P02AtanP4 : Rat := ((8491170282160832034935113220858170442230401445578263101941257894881 : Rat) / (1 * 2 ^ 272))
def q11EdgeS004G019082P02AtanP5 : Rat := ((458362878276010232716143657438121374335754522659307438344321056442092527569507286649 : Rat) / (1 * 2 ^ 340))
def q11EdgeS004G019082P02AtanP6 : Rat := ((24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS004G019082P02AtanH6_exact : hsum (-q11EdgeS004G019082P02AtanDown ^ 2) 6 0 = q11EdgeS004G019082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge8 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (-53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P02AtanH5_exact : hsum (-q11EdgeS004G019082P02AtanDown ^ 2) 5 1 = q11EdgeS004G019082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge8 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (-53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-53981119568287129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH6)) = q11EdgeS004G019082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P02AtanDown ^ 2) 5 0 q11EdgeS004G019082P02AtanH6 q11EdgeS004G019082P02AtanH5 q11EdgeS004G019082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1d4e0831a5a76a8 : q11EdgeS004G019082P02AtanH4 = N3.frac (3246141126896766500255) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanH4_exact : hsum (-q11EdgeS004G019082P02AtanDown ^ 2) 4 2 = q11EdgeS004G019082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge8 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (-53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P02AtanH4 = N3.frac (3246141126896766500255) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b1d4e0831a5a76a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53981119568287129 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-53981119568287129 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH5) = N3.frac (-53981119568287129) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-53981119568287129 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246141126896766500255 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH5)) = N3.frac (3246141126896766500255) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246141126896766500255 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246141126896766500255 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH5)) = q11EdgeS004G019082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P02AtanDown ^ 2) 4 1 q11EdgeS004G019082P02AtanH5 q11EdgeS004G019082P02AtanH4 q11EdgeS004G019082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3661895f8f177b94 : q11EdgeS004G019082P02AtanH3 = N3.frac (8622889694918118577294276783156625509115599) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanH3_exact : hsum (-q11EdgeS004G019082P02AtanDown ^ 2) 3 3 = q11EdgeS004G019082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge8 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (-53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P02AtanH3 = N3.frac (8622889694918118577294276783156625509115599) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_3661895f8f177b94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P02AtanH4 = N3.frac (3246141126896766500255) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b1d4e0831a5a76a8
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-53981119568287129 : Int) * (3246141126896766500255 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-175230332306548674498466799158291717895 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH4) = N3.frac (-175230332306548674498466799158291717895) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-175230332306548674498466799158291717895 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8622889694918118577294276783156625509115599 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH4)) = N3.frac (8622889694918118577294276783156625509115599) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8622889694918118577294276783156625509115599 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8622889694918118577294276783156625509115599 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH4)) = q11EdgeS004G019082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P02AtanDown ^ 2) 3 2 q11EdgeS004G019082P02AtanH4 q11EdgeS004G019082P02AtanH3 q11EdgeS004G019082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_53e2a343c962900b : q11EdgeS004G019082P02AtanH2 = N3.frac (17815401668545456545796346997131697716073799600052213217397530733) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanH2_exact : hsum (-q11EdgeS004G019082P02AtanDown ^ 2) 2 4 = q11EdgeS004G019082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge8 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (-53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P02AtanH2 = N3.frac (17815401668545456545796346997131697716073799600052213217397530733) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_53e2a343c962900b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P02AtanH3 = N3.frac (8622889694918118577294276783156625509115599) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_3661895f8f177b94
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-53981119568287129 : Int) * (8622889694918118577294276783156625509115599 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-465473239645525882585736549422644138477439002278748084825271 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH3) = N3.frac (-465473239645525882585736549422644138477439002278748084825271) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-465473239645525882585736549422644138477439002278748084825271 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17815401668545456545796346997131697716073799600052213217397530733 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH3)) = N3.frac (17815401668545456545796346997131697716073799600052213217397530733) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17815401668545456545796346997131697716073799600052213217397530733 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17815401668545456545796346997131697716073799600052213217397530733 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH3)) = q11EdgeS004G019082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P02AtanDown ^ 2) 2 3 q11EdgeS004G019082P02AtanH3 q11EdgeS004G019082P02AtanH2 q11EdgeS004G019082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf49ea40263d13fe : q11EdgeS004G019082P02AtanH1 = N3.frac (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanH1_exact : hsum (-q11EdgeS004G019082P02AtanDown ^ 2) 1 5 = q11EdgeS004G019082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge8 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (-53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P02AtanH1 = N3.frac (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_bf49ea40263d13fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P02AtanH2 = N3.frac (17815401668545456545796346997131697716073799600052213217397530733) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_53e2a343c962900b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53981119568287129 : Int) * (17815401668545456545796346997131697716073799600052213217397530733 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-961695327626814312907468663422321886771151718956007654736729476214925818945835557 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH2) = N3.frac (-961695327626814312907468663422321886771151718956007654736729476214925818945835557) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-961695327626814312907468663422321886771151718956007654736729476214925818945835557 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH2)) = N3.frac (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH2)) = q11EdgeS004G019082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P02AtanDown ^ 2) 1 4 q11EdgeS004G019082P02AtanH2 q11EdgeS004G019082P02AtanH1 q11EdgeS004G019082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_014183a53972fa26 : q11EdgeS004G019082P02AtanH0 = N3.frac (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanH0_exact : hsum (-q11EdgeS004G019082P02AtanDown ^ 2) 0 6 = q11EdgeS004G019082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge8 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (-53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P02AtanH0 = N3.frac (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_014183a53972fa26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P02AtanH1 = N3.frac (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_bf49ea40263d13fe
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53981119568287129 : Int) * (8763813970768924267374508556263000870191275329160814097993088791025482142196740943323 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-473080489830302502917493058266839080495534519750695613617971610257129774444249406703446782274779389667 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH1) = N3.frac (-473080489830302502917493058266839080495534519750695613617971610257129774444249406703446782274779389667) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-473080489830302502917493058266839080495534519750695613617971610257129774444249406703446782274779389667 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH1)) = N3.frac (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P02AtanDown ^ 2)) * q11EdgeS004G019082P02AtanH1)) = q11EdgeS004G019082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P02AtanDown ^ 2) 0 5 q11EdgeS004G019082P02AtanH1 q11EdgeS004G019082P02AtanH0 q11EdgeS004G019082P02AtanH1_exact hBridge33
theorem q11EdgeS004G019082P02AtanP0_exact : (q11EdgeS004G019082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef3fee437ae0d1e6 : q11EdgeS004G019082P02AtanP1 = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanP1_exact : (q11EdgeS004G019082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P02AtanP1 = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_ef3fee437ae0d1e6
  have hBridge2 : q11EdgeS004G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge10 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (53981119568287129 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02AtanP0 * (q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53981119568287129 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (53981119568287129 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P02AtanP0 * (q11EdgeS004G019082P02AtanDown ^ 2)) = q11EdgeS004G019082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02AtanDown ^ 2) 0 q11EdgeS004G019082P02AtanP0 q11EdgeS004G019082P02AtanP1 q11EdgeS004G019082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7a5ab657c83a563 : q11EdgeS004G019082P02AtanP2 = N3.frac (2913961269845711596384962987062641) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanP2_exact : (q11EdgeS004G019082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P02AtanP2 = N3.frac (2913961269845711596384962987062641) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f7a5ab657c83a563
  have hBridge2 : q11EdgeS004G019082P02AtanP1 = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_ef3fee437ae0d1e6
  have hBridge3 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge10 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53981119568287129 : Int) * (53981119568287129 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2913961269845711596384962987062641 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02AtanP1 * (q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (2913961269845711596384962987062641) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2913961269845711596384962987062641 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2913961269845711596384962987062641 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P02AtanP1 * (q11EdgeS004G019082P02AtanDown ^ 2)) = q11EdgeS004G019082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02AtanDown ^ 2) 1 q11EdgeS004G019082P02AtanP1 q11EdgeS004G019082P02AtanP2 q11EdgeS004G019082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b2afb0a2fd0c6aa : q11EdgeS004G019082P02AtanP3 = N3.frac (157298891724899153381950372886841278964371397047689) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanP3_exact : (q11EdgeS004G019082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P02AtanP3 = N3.frac (157298891724899153381950372886841278964371397047689) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_1b2afb0a2fd0c6aa
  have hBridge2 : q11EdgeS004G019082P02AtanP2 = N3.frac (2913961269845711596384962987062641) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f7a5ab657c83a563
  have hBridge3 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge10 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2913961269845711596384962987062641 : Int) * (53981119568287129 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (157298891724899153381950372886841278964371397047689 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02AtanP2 * (q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (157298891724899153381950372886841278964371397047689) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157298891724899153381950372886841278964371397047689 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (157298891724899153381950372886841278964371397047689 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P02AtanP2 * (q11EdgeS004G019082P02AtanDown ^ 2)) = q11EdgeS004G019082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02AtanDown ^ 2) 2 q11EdgeS004G019082P02AtanP2 q11EdgeS004G019082P02AtanP3 q11EdgeS004G019082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_889a0e68ac468895 : q11EdgeS004G019082P02AtanP4 = N3.frac (8491170282160832034935113220858170442230401445578263101941257894881) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanP4_exact : (q11EdgeS004G019082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P02AtanP4 = N3.frac (8491170282160832034935113220858170442230401445578263101941257894881) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_889a0e68ac468895
  have hBridge2 : q11EdgeS004G019082P02AtanP3 = N3.frac (157298891724899153381950372886841278964371397047689) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_1b2afb0a2fd0c6aa
  have hBridge3 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge10 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157298891724899153381950372886841278964371397047689 : Int) * (53981119568287129 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (8491170282160832034935113220858170442230401445578263101941257894881 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02AtanP3 * (q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (8491170282160832034935113220858170442230401445578263101941257894881) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8491170282160832034935113220858170442230401445578263101941257894881 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (8491170282160832034935113220858170442230401445578263101941257894881 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P02AtanP3 * (q11EdgeS004G019082P02AtanDown ^ 2)) = q11EdgeS004G019082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02AtanDown ^ 2) 3 q11EdgeS004G019082P02AtanP3 q11EdgeS004G019082P02AtanP4 q11EdgeS004G019082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_467993ca63053658 : q11EdgeS004G019082P02AtanP5 = N3.frac (458362878276010232716143657438121374335754522659307438344321056442092527569507286649) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanP5_exact : (q11EdgeS004G019082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P02AtanP5 = N3.frac (458362878276010232716143657438121374335754522659307438344321056442092527569507286649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_467993ca63053658
  have hBridge2 : q11EdgeS004G019082P02AtanP4 = N3.frac (8491170282160832034935113220858170442230401445578263101941257894881) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_889a0e68ac468895
  have hBridge3 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge10 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8491170282160832034935113220858170442230401445578263101941257894881 : Int) * (53981119568287129 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (458362878276010232716143657438121374335754522659307438344321056442092527569507286649 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02AtanP4 * (q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (458362878276010232716143657438121374335754522659307438344321056442092527569507286649) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (458362878276010232716143657438121374335754522659307438344321056442092527569507286649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (458362878276010232716143657438121374335754522659307438344321056442092527569507286649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P02AtanP4 * (q11EdgeS004G019082P02AtanDown ^ 2)) = q11EdgeS004G019082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02AtanDown ^ 2) 4 q11EdgeS004G019082P02AtanP4 q11EdgeS004G019082P02AtanP5 q11EdgeS004G019082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55f73b165599c7e0 : q11EdgeS004G019082P02AtanP6 = N3.frac (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanP6_exact : (q11EdgeS004G019082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P02AtanP6 = N3.frac (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_55f73b165599c7e0
  have hBridge2 : q11EdgeS004G019082P02AtanP5 = N3.frac (458362878276010232716143657438121374335754522659307438344321056442092527569507286649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_467993ca63053658
  have hBridge3 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-232338373 : Int) * (-232338373 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (53981119568287129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P02AtanDown ^ 2) = (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanDown) := pow_two q11EdgeS004G019082P02AtanDown
  have hBridge10 : (q11EdgeS004G019082P02AtanDown ^ 2) = N3.frac (53981119568287129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (458362878276010232716143657438121374335754522659307438344321056442092527569507286649 : Int) * (53981119568287129 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P02AtanP5 * (q11EdgeS004G019082P02AtanDown ^ 2)) = N3.frac (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P02AtanP5 * (q11EdgeS004G019082P02AtanDown ^ 2)) = q11EdgeS004G019082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P02AtanDown ^ 2) 5 q11EdgeS004G019082P02AtanP5 q11EdgeS004G019082P02AtanP6 q11EdgeS004G019082P02AtanP5_exact hBridge19
def q11EdgeS004G019082P02AtanSeries : QI := ⟨((-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557 : Rat) / (45045 * 2 ^ 442)), ((-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS004G019082P02AtanShifted : QI := ⟨((21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627 : Rat) / (4295825958251953125 * 2 ^ 442)), ((4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS004G019082P02AtanPositive : QI := ⟨((10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279 : Rat) / (859165191650390625 * 2 ^ 442)), ((54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS004G019082P02AtanValue : QI := ⟨((1232191638333 : Rat) / 1099511627776), ((1232191638335 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_10565eda7814cf47 : q11EdgeS004G019082P02AtanSeries.lo = N3.frac (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce38e41243c897eb : q11EdgeS004G019082P02AtanSeries.hi = N3.frac (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanSeries_exact : atser q11EdgeS004G019082P02AtanRatio = q11EdgeS004G019082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P02AtanRatio q11EdgeS004G019082P02AtanDown q11EdgeS004G019082P02AtanUp q11EdgeS004G019082P02AtanH0 q11EdgeS004G019082P02AtanP6 q11EdgeS004G019082P02AtanSeries
    q11EdgeS004G019082P02AtanDown_exact q11EdgeS004G019082P02AtanUp_exact q11EdgeS004G019082P02AtanH0_exact q11EdgeS004G019082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P02AtanDown = N3.frac (-232338373) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G019082P02AtanUp = N3.frac (-14869655871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P02AtanH0 = N3.frac (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_014183a53972fa26
  have hBridge7 : q11EdgeS004G019082P02AtanP6 = N3.frac (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_55f73b165599c7e0
  have hInt8 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-232338373 : Int) * 1 < (0 : Int) * 17179869184 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232338372 rfl
  have hBridge11 : q11EdgeS004G019082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-232338373 : Int) * (7760242451156261287078620009111392584611006113398309942814844263229281703864813426338037067403843876774173 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (-1803002105187177716202732496002186128872785998280016833063323956367075037034618563423934880254300420275723843240529 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanH0) = N3.frac (-1803002105187177716202732496002186128872785998280016833063323956367075037034618563423934880254300420275723843240529) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082P02AtanDown) = N3.frac (232338373) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-232338373) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (232338373 : Int) * (24742941337881547353118168718141616081531401817260491017673227187045039959464070856795424105340240721 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (5748734733677841978745931796712518663973641246631545800227311850297411261901868174824564830479732140545486933 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082P02AtanDown) * q11EdgeS004G019082P02AtanP6) = N3.frac (5748734733677841978745931796712518663973641246631545800227311850297411261901868174824564830479732140545486933) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5748734733677841978745931796712518663973641246631545800227311850297411261901868174824564830479732140545486933 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (5748734733677841978745931796712518663973641246631545800227311850297411261901868174824564830479732140545486933 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082P02AtanDown) * q11EdgeS004G019082P02AtanP6) / (13 : Rat)) = N3.frac (5748734733677841978745931796712518663973641246631545800227311850297411261901868174824564830479732140545486933) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1803002105187177716202732496002186128872785998280016833063323956367075037034618563423934880254300420275723843240529 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (5748734733677841978745931796712518663973641246631545800227311850297411261901868174824564830479732140545486933 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanH0) - (((-q11EdgeS004G019082P02AtanDown) * q11EdgeS004G019082P02AtanP6) / (13 : Rat))) = N3.frac (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1803002105187177716202732496002186128872785998280016833063323956367075037034618563423934880254300420275723843240529 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (5748734733677841978745931796712518663973641246631545800227311850297411261901868174824564830479732140545486933 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-6917979826939462559064238379587229376225579995691426111938624375694791867123768641338941827434304269578705455412393107964671335845908867 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanH0) + (((-q11EdgeS004G019082P02AtanDown) * q11EdgeS004G019082P02AtanP6) / (13 : Rat))) = N3.frac (-6917979826939462559064238379587229376225579995691426111938624375694791867123768641338941827434304269578705455412393107964671335845908867) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-14869655871 : Int) * 17179869184 - (-232338373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge44 : (q11EdgeS004G019082P02AtanUp - q11EdgeS004G019082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6917979826939462559064238379587229376225579995691426111938624375694791867123768641338941827434304269578705455412393107964671335845908867 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanH0) + (((-q11EdgeS004G019082P02AtanDown) * q11EdgeS004G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P02AtanUp - q11EdgeS004G019082P02AtanDown)) = N3.frac (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082P02AtanSeries.lo = N3.frac (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_10565eda7814cf47
  have hBridge53 : q11EdgeS004G019082P02AtanSeries.hi = N3.frac (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ce38e41243c897eb
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanH0) - (((-q11EdgeS004G019082P02AtanDown) * q11EdgeS004G019082P02AtanP6) / (13 : Rat))) = q11EdgeS004G019082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082P02AtanDown * q11EdgeS004G019082P02AtanH0) + (((-q11EdgeS004G019082P02AtanDown) * q11EdgeS004G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P02AtanUp - q11EdgeS004G019082P02AtanDown)) = q11EdgeS004G019082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_55b0dc31be5e86d2 : q11EdgeS004G019082P02AtanShifted.lo = N3.frac (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_533401ed544f4230 : q11EdgeS004G019082P02AtanShifted.hi = N3.frac (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanShifted_exact : atanS q11EdgeS004G019082P02AtanReduced = q11EdgeS004G019082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P02AtanReduced q11EdgeS004G019082P02AtanRatio q11EdgeS004G019082P02AtanIndex q11EdgeS004G019082P02AtanSeries q11EdgeS004G019082P02AtanShifted
    q11EdgeS004G019082P02AtanIndex_exact q11EdgeS004G019082P02AtanRatio_exact q11EdgeS004G019082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P02AtanSeries.lo = N3.frac (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_10565eda7814cf47
  have hBridge9 : q11EdgeS004G019082P02AtanSeries.hi = N3.frac (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ce38e41243c897eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-6917979826939462559064278218318933763670492704998777329692965713028631023736164216610064388494349249525156989646668332508405316070354557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G019082P02AtanSeries.lo) = N3.frac (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-6917979826474192776030539189903025859814077316174699722186654883152963664262274752803947380985934769824690220944272074438621692489421187 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G019082P02AtanSeries.hi) = N3.frac (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P02AtanShifted.lo = N3.frac (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_55b0dc31be5e86d2
  have hBridge21 : q11EdgeS004G019082P02AtanShifted.hi = N3.frac (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_533401ed544f4230
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G019082P02AtanSeries.lo) = q11EdgeS004G019082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G019082P02AtanSeries.hi) = q11EdgeS004G019082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e8b9d45b46040746 : q11EdgeS004G019082P02AtanPositive.lo = N3.frac (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33eb959e3309a6dc : q11EdgeS004G019082P02AtanPositive.hi = N3.frac (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P02AtanPositive_exact : atanP q11EdgeS004G019082P02AtanMagnitude = q11EdgeS004G019082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P02AtanMagnitude q11EdgeS004G019082P02AtanReduced q11EdgeS004G019082P02AtanShifted q11EdgeS004G019082P02AtanPositive
    q11EdgeS004G019082P02AtanReduced_exact q11EdgeS004G019082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P02AtanMagnitude = N3.frac (362281955457664255349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (362281955457664255349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187224162667664255348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P02AtanShifted.lo = N3.frac (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_55b0dc31be5e86d2
  have hBridge24 : q11EdgeS004G019082P02AtanShifted.hi = N3.frac (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_533401ed544f4230
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) - (4392051937268165298115275527946163692254768950797602822038002272001261252977780688037517454151573057754266851348030994854283915337222700934093603791049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P02AtanShifted.hi) = N3.frac (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) - (21960259686296454906299672034708933843719292085936508825984390373478799327755071683319100590349139347356116515792618088045554242868312631651642866244627 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P02AtanShifted.lo) = N3.frac (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P02AtanPositive.lo = N3.frac (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e8b9d45b46040746
  have hBridge46 : q11EdgeS004G019082P02AtanPositive.hi = N3.frac (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_33eb959e3309a6dc
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P02AtanShifted.hi) = q11EdgeS004G019082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P02AtanShifted.lo) = q11EdgeS004G019082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P02AtanValue_exact : atanI q11EdgeS004G019082P02AtanArgument = q11EdgeS004G019082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P02AtanArgument q11EdgeS004G019082P02AtanMagnitude q11EdgeS004G019082P02AtanPositive q11EdgeS004G019082P02AtanValue
    q11EdgeS004G019082P02AtanMagnitude_exact q11EdgeS004G019082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P02AtanArgument = N3.frac (362281955457664255349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (362281955457664255349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362281955457664255349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P02AtanPositive.lo = N3.frac (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e8b9d45b46040746
  have hBridge10 : q11EdgeS004G019082P02AtanPositive.hi = N3.frac (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_33eb959e3309a6dc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1232191638333 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 572527887957256953733634937514343601869521437062217221670472085685766612059598613686556764904057925432653498782699440491558611571764473653594112917504 rfl
  have hInt13 : (10934859013045512232658039499914983365235684014201716332280154701653205106226015987009962423052067501339224793572817073803083119277982321081508930068279 : Int) * 1099511627776 < ((1232191638333 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9184886672329626276712432790979813071669096380149006030560328907188109701229808119894353166577267644520236118229521176151889899301835526346405887082495 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P02AtanPositive.lo) = N3.frac (1232191638333) 1099511627776 := root129_rdn_cert (1232191638333 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1232191638335 : Int)-1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) < (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2862639761642185144449968651997194438862708878913281387941176383121622021419435771794316472259769228155512409983915960319306798304758856168225718140927 rfl
  have hInt17 : (54674295065271932747810838468603973524494124432272440862444859940223813049569681716740145703501298616450864457098655394490103170633017993842456015823853 : Int) * 1099511627776 ≤ (1232191638335 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45924433039792231007780369990473588928830380207142834873212828581247759545027597896110233185146858621608935675077187122897935756063241143831774281859072 rfl
  have hBridge18 : (rup q11EdgeS004G019082P02AtanPositive.hi) = N3.frac (1232191638335) 1099511627776 := root129_rup_cert (1232191638335 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P02AtanValue.lo = N3.frac (1232191638333) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082P02AtanValue.hi = N3.frac (1232191638335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1232191638333 : Int) * 1099511627776 = (1232191638333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P02AtanPositive.lo) = q11EdgeS004G019082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1232191638335 : Int) * 1099511627776 = (1232191638335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P02AtanPositive.hi) = q11EdgeS004G019082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P02 : EV := ⟨⟨((11316061995 : Rat) / 68719476736), ((181056991935 : Rat) / 1099511627776)⟩, ⟨((1237324309147 : Rat) / 2199023255552), ((618662154581 : Rat) / 1099511627776)⟩, ⟨((1232191638333 : Rat) / 1099511627776), ((1232191638335 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082P02AtU_exact : edge q11EdgeS004G019082P02U q11EdgeS004G019082Y = q11EdgeS004G019082P02 := by
  refine q11Edge082_exact q11EdgeS004G019082P02U q11EdgeS004G019082Y q11EdgeS004G019082P02LogArgument q11EdgeS004G019082P02AtanArgument q11EdgeS004G019082P02LogValue q11EdgeS004G019082P02AtanValue q11EdgeS004G019082P02
    q11EdgeS004G019082P02LogArgument_exact q11EdgeS004G019082P02AtanArgument_exact q11EdgeS004G019082P02LogValue_exact q11EdgeS004G019082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P02U = N3.frac (362281955457664255349) (229218770443457005000) := rfl
  have hBridge5 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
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
  have hInt17 : 0 < (229218770443457005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229218770443457004999 rfl
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (362281955457664255349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362281955457664255349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P02LogValue.lo = N3.frac (1237324309147) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G019082P02LogValue.hi = N3.frac (618662154581) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1237324309147 : Int) * (2199023255552 : Int) = (1237324309147 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.lo) = N3.frac (1237324309147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (618662154581 : Int) * (1099511627776 : Int) = (618662154581 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.hi) = N3.frac (618662154581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P02AtanValue.lo = N3.frac (1232191638333) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082P02AtanValue.hi = N3.frac (1232191638335) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1237324309147 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-961698946405 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.lo) - (1 : Rat)) = N3.frac (-961698946405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (100811481362839475574487908352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (362281955457664255349 : Int) * (-961698946405 : Int) * (100811481362839475574487908352000 : Int) = (-69681234973035770790272437114069 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.lo) - (1 : Rat))) = N3.frac (-69681234973035770790272437114069) (100811481362839475574487908352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1232191638333 : Int) * (393794849073591701462843392 : Int) = (337038669532607710967296875 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.lo) = N3.frac (337038669532607710967296875) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (100811481362839475574487908352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (100811481362839475574487908352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-69681234973035770790272437114069 : Int) * 393794849073591701462843392 + (337038669532607710967296875 : Int) * 100811481362839475574487908352000) * (100811481362839475574487908352000 : Int) = (16600664427311803217355562885931 : Int) * 100811481362839475574487908352000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.lo)) = N3.frac (16600664427311803217355562885931) (100811481362839475574487908352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((618662154581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-480849473195 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.hi) - (1 : Rat)) = N3.frac (-480849473195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (50405740681419737787243954176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (362281955457664255349 : Int) * (-480849473195 : Int) * (50405740681419737787243954176000 : Int) = (-34840617485974462461949722174011 : Int) * 229218770443457005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.hi) - (1 : Rat))) = N3.frac (-34840617485974462461949722174011) (50405740681419737787243954176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1232191638335 : Int) * (393794849073591701462843392 : Int) = (337038669533154766569765625 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.hi) = N3.frac (337038669533154766569765625) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (50405740681419737787243954176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (50405740681419737787243954176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-34840617485974462461949722174011 : Int) * 393794849073591701462843392 + (337038669533154766569765625 : Int) * 50405740681419737787243954176000) * (50405740681419737787243954176000 : Int) = (8300332214269347658980277825989 : Int) * 50405740681419737787243954176000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.hi)) = N3.frac (8300332214269347658980277825989) (50405740681419737787243954176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (100811481362839475574487908352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (181056991920 : Int) * 100811481362839475574487908352000 ≤ (16600664427311803217355562885931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81882070065314302252961503379456 rfl
  have hInt80 : (16600664427311803217355562885931 : Int) * 1099511627776 < ((181056991920 : Int)+1) * 100811481362839475574487908352000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18929411297525173321526404972543 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.lo))) = N3.frac (181056991920) 1099511627776 := root129_rdn_cert (181056991920 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (50405740681419737787243954176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((181056991935 : Int)-1) * 50405740681419737787243954176000 < (8300332214269347658980277825989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9751730813636597399586250686463 rfl
  have hInt84 : (8300332214269347658980277825989 : Int) * 1099511627776 ≤ (181056991935 : Int) * 50405740681419737787243954176000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40654009867783140387657703489536 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.hi))) = N3.frac (181056991935) 1099511627776 := root129_rup_cert (181056991935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P02.g.lo = N3.frac (11316061995) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181056991920 : Int) * 68719476736 = (11316061995 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.lo))) = q11EdgeS004G019082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P02.g.hi = N3.frac (181056991935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (181056991935 : Int) * 1099511627776 = (181056991935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P02AtanValue.hi))) = q11EdgeS004G019082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P02.l.lo = N3.frac (1237324309147) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1237324309147 : Int) * 2199023255552 = (1237324309147 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.lo) = q11EdgeS004G019082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P02.l.hi = N3.frac (618662154581) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (618662154581 : Int) * 1099511627776 = (618662154581 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P02LogValue.hi) = q11EdgeS004G019082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P02.a.lo = N3.frac (1232191638333) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1232191638333 : Int) * 1099511627776 = (1232191638333 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082P02AtanValue.lo = q11EdgeS004G019082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P02.a.hi = N3.frac (1232191638335) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1232191638335 : Int) * 1099511627776 = (1232191638335 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082P02AtanValue.hi = q11EdgeS004G019082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P02_exact : edge (q11EdgeS004G019082X - pinnedEdge 2) q11EdgeS004G019082Y = q11EdgeS004G019082P02 := by
  rw [q11EdgeS004G019082P02U_exact]
  exact q11EdgeS004G019082P02AtU_exact

end Li2Lean.P0.Q11Data
end
