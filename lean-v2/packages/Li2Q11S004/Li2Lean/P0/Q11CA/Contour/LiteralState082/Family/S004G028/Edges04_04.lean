/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082P04U : Rat := ((7242828640072813337971 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082P04LogArgument : Rat := ((82726943340175281564988518361066479070396841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082P04AtanArgument : Rat := ((7242828640072813337971 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082P04U_exact : q11EdgeS004G028082X - pinnedEdge 4 = q11EdgeS004G028082P04U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (24 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (7242828640072813337971 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 4) = N3.frac (7242828640072813337971) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P04U = N3.frac (7242828640072813337971) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7242828640072813337971 : Int) * 6154378315848907645000 = (7242828640072813337971 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 4) = q11EdgeS004G028082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P04LogArgument_exact : q11EdgeS004G028082P04U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P04LogArgument := by
  have hBridge1 : q11EdgeS004G028082P04U = N3.frac (7242828640072813337971) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7242828640072813337971 : Int) * (7242828640072813337971 : Int) * (37876372454591236829372080539739446025000000 : Int) = (52458566709458998659266018361066479070396841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082P04U * q11EdgeS004G028082P04U) = N3.frac (52458566709458998659266018361066479070396841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04U ^ 2) = (q11EdgeS004G028082P04U * q11EdgeS004G028082P04U) := pow_two q11EdgeS004G028082P04U
  have hBridge8 : (q11EdgeS004G028082P04U ^ 2) = N3.frac (52458566709458998659266018361066479070396841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((52458566709458998659266018361066479070396841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (82726943340175281564988518361066479070396841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P04U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (82726943340175281564988518361066479070396841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P04LogArgument = N3.frac (82726943340175281564988518361066479070396841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82726943340175281564988518361066479070396841 : Int) * 37876372454591236829372080539739446025000000 = (82726943340175281564988518361066479070396841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082P04U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P04AtanArgument_exact : q11EdgeS004G028082P04U / q11EdgeS004G028082Y = q11EdgeS004G028082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P04U = N3.frac (7242828640072813337971) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7242828640072813337971 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (7242828640072813337971 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P04U / q11EdgeS004G028082Y) = N3.frac (7242828640072813337971) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P04AtanArgument = N3.frac (7242828640072813337971) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7242828640072813337971 : Int) * 5501670349150000000000 = (7242828640072813337971 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P04U / q11EdgeS004G028082Y) = q11EdgeS004G028082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P04LogK : Int := 1
def q11EdgeS004G028082P04LogDown : Rat := ((1200738484683 : Rat) / 1099511627776)
def q11EdgeS004G028082P04LogUp : Rat := ((300184621171 : Rat) / 274877906944)
def q11EdgeS004G028082P04LogY : Rat := ((101226856907 : Rat) / 2300250112459)
theorem q11EdgeS004G028082P04LogK_exact : logRed q11EdgeS004G028082P04LogArgument = q11EdgeS004G028082P04LogK := by
  have hBridge1 : q11EdgeS004G028082P04LogArgument = N3.frac (82726943340175281564988518361066479070396841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17725160503858147565004956405261834012044761 : Int) * 82726943340175281564988518361066479070396841 + (-38714065093116916939866200740533539521782245 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P04LogArgument.num = (82726943340175281564988518361066479070396841 : Int) ∧ q11EdgeS004G028082P04LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (17725160503858147565004956405261834012044761) (-38714065093116916939866200740533539521782245) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 82726943340175281564988518361066479070396841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (82726943340175281564988518361066479070396841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 82726943340175281564988518361066479070396841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75752744909182473658744161079478892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82726943340175281564988518361066479070396841 : Int) * 1 * (75752744909182473658744161079478892050000000 : Int) = (82726943340175281564988518361066479070396841 : Int) * 37876372454591236829372080539739446025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P04LogArgument / pow2z (1 : Int)) = N3.frac (82726943340175281564988518361066479070396841) (75752744909182473658744161079478892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (75752744909182473658744161079478892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75752744909182473658744161079478892049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (82726943340175281564988518361066479070396841 : Int) * 3 ≤ (4 : Int) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54830149616204049940011089234716130988809477 rfl
  have hBridge42 : (q11EdgeS004G028082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (75752744909182473658744161079478892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75752744909182473658744161079478892049999999 rfl
  have hInt45 : (2 : Int) * 75752744909182473658744161079478892050000000 ≤ (82726943340175281564988518361066479070396841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96675340202160897377477232924241653111190523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 82726943340175281564988518361066479070396841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G028082P04LogDown_exact : rdn (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK) = q11EdgeS004G028082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogArgument = N3.frac (82726943340175281564988518361066479070396841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75752744909182473658744161079478892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82726943340175281564988518361066479070396841 : Int) * 1 * (75752744909182473658744161079478892050000000 : Int) = (82726943340175281564988518361066479070396841 : Int) * 37876372454591236829372080539739446025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK) = N3.frac (82726943340175281564988518361066479070396841) (75752744909182473658744161079478892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (75752744909182473658744161079478892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1200738484683 : Int) * 75752744909182473658744161079478892050000000 ≤ (82726943340175281564988518361066479070396841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59440457337623726579117738640330472048255616 rfl
  have hInt18 : (82726943340175281564988518361066479070396841 : Int) * 1099511627776 < ((1200738484683 : Int)+1) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16312287571558747079626422439148420001744383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK)) = N3.frac (1200738484683) 1099511627776 := root129_rdn_cert (1200738484683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P04LogDown = N3.frac (1200738484683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1200738484683 : Int) * 1099511627776 = (1200738484683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK)) = q11EdgeS004G028082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P04LogUp_exact : rup (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK) = q11EdgeS004G028082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogArgument = N3.frac (82726943340175281564988518361066479070396841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75752744909182473658744161079478892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82726943340175281564988518361066479070396841 : Int) * 1 * (75752744909182473658744161079478892050000000 : Int) = (82726943340175281564988518361066479070396841 : Int) * 37876372454591236829372080539739446025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK) = N3.frac (82726943340175281564988518361066479070396841) (75752744909182473658744161079478892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (75752744909182473658744161079478892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1200738484684 : Int)-1) * 75752744909182473658744161079478892050000000 < (82726943340175281564988518361066479070396841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59440457337623726579117738640330472048255615 rfl
  have hInt18 : (82726943340175281564988518361066479070396841 : Int) * 1099511627776 ≤ (1200738484684 : Int) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16312287571558747079626422439148420001744384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK)) = N3.frac (1200738484684) 1099511627776 := root129_rup_cert (1200738484684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P04LogUp = N3.frac (300184621171) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1200738484684 : Int) * 274877906944 = (300184621171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P04LogArgument / pow2z q11EdgeS004G028082P04LogK)) = q11EdgeS004G028082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P04LogY_exact : logCoordinate q11EdgeS004G028082P04LogDown = q11EdgeS004G028082P04LogY := by
  have hBridge1 : q11EdgeS004G028082P04LogDown = N3.frac (1200738484683) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1200738484683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (101226856907 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P04LogDown - (1 : Rat)) = N3.frac (101226856907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1200738484683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2300250112459 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P04LogDown + (1 : Rat)) = N3.frac (2300250112459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101226856907 : Int) * 1099511627776 * (2300250112459 : Int) = (101226856907 : Int) * 1099511627776 * (2300250112459 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P04LogDown - (1 : Rat)) / (q11EdgeS004G028082P04LogDown + (1 : Rat))) = N3.frac (101226856907) (2300250112459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P04LogDown = ((q11EdgeS004G028082P04LogDown - (1 : Rat)) / (q11EdgeS004G028082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P04LogDown = N3.frac (101226856907) (2300250112459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt23 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101226856907 : Int) * 2300250112459 = (101226856907 : Int) * 2300250112459 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P04LogDown = q11EdgeS004G028082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P04LogH0 : Rat := ((1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068 : Rat) / 1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315)
def q11EdgeS004G028082P04LogH1 : Rat := ((82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297 : Rat) / 246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115)
def q11EdgeS004G028082P04LogH2 : Rat := ((9345276563819721881609926939343154472885837994481645152191080388280936568608 : Rat) / 46661738708652327427427834659993294823981020958081526931802034265399826460915)
def q11EdgeS004G028082P04LogH3 : Rat := ((252346595852368523415653385651070248431172804311965 : Rat) / 1763765290906522201554659896405101003942682330172943)
def q11EdgeS004G028082P04LogH4 : Rat := ((5299534387961590536341212 : Rat) / 47620355218808779323240129)
def q11EdgeS004G028082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P04LogP1 : Rat := ((10246876559270253606649 : Rat) / 5291150579867642147026681)
def q11EdgeS004G028082P04LogP2 : Rat := ((104998479220922191174986726293488792417009201 : Rat) / 27996274458833685738962855498493666729248925875761)
def q11EdgeS004G028082P04LogP3 : Rat := ((1075906455487892400816002458617739303202585280449975777584067777449 : Rat) / 148132503836991515642628046539661253409463558597084212481911219890158179241)
def q11EdgeS004G028082P04LogP4 : Rat := ((11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401 : Rat) / 783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121)
def q11EdgeS004G028082P04LogP5 : Rat := ((112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249 : Rat) / 4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401)
def q11EdgeS004G028082P04LogP6 : Rat := ((1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601 : Rat) / 21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081)
theorem q11EdgeS004G028082P04LogH6_exact : hsum (q11EdgeS004G028082P04LogY ^ 2) 6 0 = q11EdgeS004G028082P04LogH6 := by
  have hBridge1 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt2 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge6 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge8 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P04LogH5_exact : hsum (q11EdgeS004G028082P04LogY ^ 2) 5 1 = q11EdgeS004G028082P04LogH5 := by
  have hBridge1 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt2 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge6 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge8 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10246876559270253606649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5291150579867642147026681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH6)) = q11EdgeS004G028082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 5 0 q11EdgeS004G028082P04LogH6 q11EdgeS004G028082P04LogH5 q11EdgeS004G028082P04LogH6_exact hBridge32
theorem q11EdgeS004G028082P04LogH4_exact : hsum (q11EdgeS004G028082P04LogY ^ 2) 4 2 = q11EdgeS004G028082P04LogH4 := by
  have hBridge1 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt2 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge6 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge8 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogH4 = N3.frac (5299534387961590536341212) (47620355218808779323240129) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10246876559270253606649 : Int) * (1 : Int) * (5291150579867642147026681 : Int) = (931534232660932146059 : Int) * 5291150579867642147026681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH5) = N3.frac (931534232660932146059) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47620355218808779323240129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5291150579867642147026681 + (931534232660932146059 : Int) * 9) * (47620355218808779323240129 : Int) = (5299534387961590536341212 : Int) * 9 * 5291150579867642147026681 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH5)) = N3.frac (5299534387961590536341212) (47620355218808779323240129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47620355218808779323240129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47620355218808779323240129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5299534387961590536341212 : Int) * 47620355218808779323240129 = (5299534387961590536341212 : Int) * 47620355218808779323240129 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH5)) = q11EdgeS004G028082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 4 1 q11EdgeS004G028082P04LogH5 q11EdgeS004G028082P04LogH4 q11EdgeS004G028082P04LogH5_exact hBridge32
theorem q11EdgeS004G028082P04LogH3_exact : hsum (q11EdgeS004G028082P04LogY ^ 2) 3 3 = q11EdgeS004G028082P04LogH3 := by
  have hBridge1 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt2 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge6 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge8 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogH3 = N3.frac (252346595852368523415653385651070248431172804311965) (1763765290906522201554659896405101003942682330172943) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P04LogH4 = N3.frac (5299534387961590536341212) (47620355218808779323240129) := rfl
  have hInt19 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47620355218808779323240129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251966470129503171650665699486443000563240332881849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10246876559270253606649 : Int) * (5299534387961590536341212 : Int) * (251966470129503171650665699486443000563240332881849 : Int) = (54303674695050252141098023518178266847495918588 : Int) * 5291150579867642147026681 * 47620355218808779323240129 := rfl
  have hBridge23 : ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH4) = N3.frac (54303674695050252141098023518178266847495918588) (251966470129503171650665699486443000563240332881849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251966470129503171650665699486443000563240332881849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1763765290906522201554659896405101003942682330172943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251966470129503171650665699486443000563240332881849 + (54303674695050252141098023518178266847495918588 : Int) * 7) * (1763765290906522201554659896405101003942682330172943 : Int) = (252346595852368523415653385651070248431172804311965 : Int) * 7 * 251966470129503171650665699486443000563240332881849 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH4)) = N3.frac (252346595852368523415653385651070248431172804311965) (1763765290906522201554659896405101003942682330172943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1763765290906522201554659896405101003942682330172943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1763765290906522201554659896405101003942682330172943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252346595852368523415653385651070248431172804311965 : Int) * 1763765290906522201554659896405101003942682330172943 = (252346595852368523415653385651070248431172804311965 : Int) * 1763765290906522201554659896405101003942682330172943 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH4)) = q11EdgeS004G028082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 3 2 q11EdgeS004G028082P04LogH4 q11EdgeS004G028082P04LogH3 q11EdgeS004G028082P04LogH4_exact hBridge32
theorem q11EdgeS004G028082P04LogH2_exact : hsum (q11EdgeS004G028082P04LogY ^ 2) 2 4 = q11EdgeS004G028082P04LogH2 := by
  have hBridge1 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt2 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge6 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge8 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogH2 = N3.frac (9345276563819721881609926939343154472885837994481645152191080388280936568608) (46661738708652327427427834659993294823981020958081526931802034265399826460915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P04LogH3 = N3.frac (252346595852368523415653385651070248431172804311965) (1763765290906522201554659896405101003942682330172943) := rfl
  have hInt19 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1763765290906522201554659896405101003942682330172943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9332347741730465485485566931998658964796204191616305386360406853079965292183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10246876559270253606649 : Int) * (252346595852368523415653385651070248431172804311965 : Int) * (9332347741730465485485566931998658964796204191616305386360406853079965292183 : Int) = (2585764417851279224872001468899101617926760573067953166134707040194255285 : Int) * 5291150579867642147026681 * 1763765290906522201554659896405101003942682330172943 := rfl
  have hBridge23 : ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH3) = N3.frac (2585764417851279224872001468899101617926760573067953166134707040194255285) (9332347741730465485485566931998658964796204191616305386360406853079965292183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9332347741730465485485566931998658964796204191616305386360406853079965292183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46661738708652327427427834659993294823981020958081526931802034265399826460915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9332347741730465485485566931998658964796204191616305386360406853079965292183 + (2585764417851279224872001468899101617926760573067953166134707040194255285 : Int) * 5) * (46661738708652327427427834659993294823981020958081526931802034265399826460915 : Int) = (9345276563819721881609926939343154472885837994481645152191080388280936568608 : Int) * 5 * 9332347741730465485485566931998658964796204191616305386360406853079965292183 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH3)) = N3.frac (9345276563819721881609926939343154472885837994481645152191080388280936568608) (46661738708652327427427834659993294823981020958081526931802034265399826460915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46661738708652327427427834659993294823981020958081526931802034265399826460915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46661738708652327427427834659993294823981020958081526931802034265399826460915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9345276563819721881609926939343154472885837994481645152191080388280936568608 : Int) * 46661738708652327427427834659993294823981020958081526931802034265399826460915 = (9345276563819721881609926939343154472885837994481645152191080388280936568608 : Int) * 46661738708652327427427834659993294823981020958081526931802034265399826460915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH3)) = q11EdgeS004G028082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 2 3 q11EdgeS004G028082P04LogH3 q11EdgeS004G028082P04LogH2 q11EdgeS004G028082P04LogH3_exact hBridge32
theorem q11EdgeS004G028082P04LogH1_exact : hsum (q11EdgeS004G028082P04LogY ^ 2) 1 5 = q11EdgeS004G028082P04LogH1 := by
  have hBridge1 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt2 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge6 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge8 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogH1 = N3.frac (82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297) (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P04LogH2 = N3.frac (9345276563819721881609926939343154472885837994481645152191080388280936568608) (46661738708652327427427834659993294823981020958081526931802034265399826460915) := rfl
  have hInt19 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46661738708652327427427834659993294823981020958081526931802034265399826460915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10246876559270253606649 : Int) * (9345276563819721881609926939343154472885837994481645152191080388280936568608 : Int) * (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) = (95759895361701970347072786998799171767248767780071675262986150681171193211176024880589906233474592 : Int) * 5291150579867642147026681 * 46661738708652327427427834659993294823981020958081526931802034265399826460915 := rfl
  have hBridge23 : ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH2) = N3.frac (95759895361701970347072786998799171767248767780071675262986150681171193211176024880589906233474592) (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 + (95759895361701970347072786998799171767248767780071675262986150681171193211176024880589906233474592 : Int) * 3) * (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) = (82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297 : Int) * 3 * 246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH2)) = N3.frac (82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297) (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297 : Int) * 246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 = (82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297 : Int) * 246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH2)) = q11EdgeS004G028082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 1 4 q11EdgeS004G028082P04LogH2 q11EdgeS004G028082P04LogH1 q11EdgeS004G028082P04LogH2_exact hBridge32
theorem q11EdgeS004G028082P04LogH0_exact : hsum (q11EdgeS004G028082P04LogY ^ 2) 0 6 = q11EdgeS004G028082P04LogH0 := by
  have hBridge1 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt2 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge6 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge8 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P04LogH0 = N3.frac (1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068) (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P04LogH1 = N3.frac (82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297) (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115) := rfl
  have hInt19 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10246876559270253606649 : Int) * (82393855170667757215182226966367404486458475937983527396905958739040419277956644838212534891003032297 : Int) * (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) = (844279663176223622310942199236186727631387287100287371414705789261859408325530502922225302925170678290743547602459680942753 : Int) * 5291150579867642147026681 * 246894285825918165734505462538105815944073681510610367164928917765077744254236406439995834954308673115 := rfl
  have hBridge23 : ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH1) = N3.frac (844279663176223622310942199236186727631387287100287371414705789261859408325530502922225302925170678290743547602459680942753) (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 + (844279663176223622310942199236186727631387287100287371414705789261859408325530502922225302925170678290743547602459680942753 : Int) * 1) * (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) = (1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068 : Int) * 1 * 1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH1)) = N3.frac (1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068) (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068 : Int) * 1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 = (1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068 : Int) * 1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P04LogY ^ 2) * q11EdgeS004G028082P04LogH1)) = q11EdgeS004G028082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 0 5 q11EdgeS004G028082P04LogH1 q11EdgeS004G028082P04LogH0 q11EdgeS004G028082P04LogH1_exact hBridge32
theorem q11EdgeS004G028082P04LogP0_exact : (q11EdgeS004G028082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P04LogP0 := by
  have hBridge1 : q11EdgeS004G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P04LogP1_exact : (q11EdgeS004G028082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P04LogP1 := by
  have hBridge1 : q11EdgeS004G028082P04LogP1 = N3.frac (10246876559270253606649) (5291150579867642147026681) := rfl
  have hBridge2 : q11EdgeS004G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt4 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge8 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge10 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10246876559270253606649 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 1 * 5291150579867642147026681 := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogP0 * (q11EdgeS004G028082P04LogY ^ 2)) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10246876559270253606649 : Int) * 5291150579867642147026681 = (10246876559270253606649 : Int) * 5291150579867642147026681 := rfl
  have hBridge19 : (q11EdgeS004G028082P04LogP0 * (q11EdgeS004G028082P04LogY ^ 2)) = q11EdgeS004G028082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 0 q11EdgeS004G028082P04LogP0 q11EdgeS004G028082P04LogP1 q11EdgeS004G028082P04LogP0_exact hBridge19
theorem q11EdgeS004G028082P04LogP2_exact : (q11EdgeS004G028082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P04LogP2 := by
  have hBridge1 : q11EdgeS004G028082P04LogP2 = N3.frac (104998479220922191174986726293488792417009201) (27996274458833685738962855498493666729248925875761) := rfl
  have hBridge2 : q11EdgeS004G028082P04LogP1 = N3.frac (10246876559270253606649) (5291150579867642147026681) := rfl
  have hBridge3 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt4 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge8 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge10 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge9.trans hBridge8
  have hInt11 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27996274458833685738962855498493666729248925875761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10246876559270253606649 : Int) * (10246876559270253606649 : Int) * (27996274458833685738962855498493666729248925875761 : Int) = (104998479220922191174986726293488792417009201 : Int) * 5291150579867642147026681 * 5291150579867642147026681 := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogP1 * (q11EdgeS004G028082P04LogY ^ 2)) = N3.frac (104998479220922191174986726293488792417009201) (27996274458833685738962855498493666729248925875761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27996274458833685738962855498493666729248925875761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27996274458833685738962855498493666729248925875761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104998479220922191174986726293488792417009201 : Int) * 27996274458833685738962855498493666729248925875761 = (104998479220922191174986726293488792417009201 : Int) * 27996274458833685738962855498493666729248925875761 := rfl
  have hBridge19 : (q11EdgeS004G028082P04LogP1 * (q11EdgeS004G028082P04LogY ^ 2)) = q11EdgeS004G028082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 1 q11EdgeS004G028082P04LogP1 q11EdgeS004G028082P04LogP2 q11EdgeS004G028082P04LogP1_exact hBridge19
theorem q11EdgeS004G028082P04LogP3_exact : (q11EdgeS004G028082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P04LogP3 := by
  have hBridge1 : q11EdgeS004G028082P04LogP3 = N3.frac (1075906455487892400816002458617739303202585280449975777584067777449) (148132503836991515642628046539661253409463558597084212481911219890158179241) := rfl
  have hBridge2 : q11EdgeS004G028082P04LogP2 = N3.frac (104998479220922191174986726293488792417009201) (27996274458833685738962855498493666729248925875761) := rfl
  have hBridge3 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt4 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge8 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge10 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge9.trans hBridge8
  have hInt11 : (27996274458833685738962855498493666729248925875761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148132503836991515642628046539661253409463558597084212481911219890158179241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104998479220922191174986726293488792417009201 : Int) * (10246876559270253606649 : Int) * (148132503836991515642628046539661253409463558597084212481911219890158179241 : Int) = (1075906455487892400816002458617739303202585280449975777584067777449 : Int) * 27996274458833685738962855498493666729248925875761 * 5291150579867642147026681 := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogP2 * (q11EdgeS004G028082P04LogY ^ 2)) = N3.frac (1075906455487892400816002458617739303202585280449975777584067777449) (148132503836991515642628046539661253409463558597084212481911219890158179241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148132503836991515642628046539661253409463558597084212481911219890158179241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148132503836991515642628046539661253409463558597084212481911219890158179241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1075906455487892400816002458617739303202585280449975777584067777449 : Int) * 148132503836991515642628046539661253409463558597084212481911219890158179241 = (1075906455487892400816002458617739303202585280449975777584067777449 : Int) * 148132503836991515642628046539661253409463558597084212481911219890158179241 := rfl
  have hBridge19 : (q11EdgeS004G028082P04LogP2 * (q11EdgeS004G028082P04LogY ^ 2)) = q11EdgeS004G028082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 2 q11EdgeS004G028082P04LogP2 q11EdgeS004G028082P04LogP3 q11EdgeS004G028082P04LogP2_exact hBridge19
theorem q11EdgeS004G028082P04LogP4_exact : (q11EdgeS004G028082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P04LogP4 := by
  have hBridge1 : q11EdgeS004G028082P04LogP4 = N3.frac (11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401) (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121) := rfl
  have hBridge2 : q11EdgeS004G028082P04LogP3 = N3.frac (1075906455487892400816002458617739303202585280449975777584067777449) (148132503836991515642628046539661253409463558597084212481911219890158179241) := rfl
  have hBridge3 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt4 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge8 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge10 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge9.trans hBridge8
  have hInt11 : (148132503836991515642628046539661253409463558597084212481911219890158179241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1075906455487892400816002458617739303202585280449975777584067777449 : Int) * (10246876559270253606649 : Int) * (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 : Int) = (11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401 : Int) * 148132503836991515642628046539661253409463558597084212481911219890158179241 * 5291150579867642147026681 := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogP3 * (q11EdgeS004G028082P04LogY ^ 2)) = N3.frac (11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401) (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401 : Int) * 783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 = (11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401 : Int) * 783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 := rfl
  have hBridge19 : (q11EdgeS004G028082P04LogP3 * (q11EdgeS004G028082P04LogY ^ 2)) = q11EdgeS004G028082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 3 q11EdgeS004G028082P04LogP3 q11EdgeS004G028082P04LogP4 q11EdgeS004G028082P04LogP3_exact hBridge19
theorem q11EdgeS004G028082P04LogP5_exact : (q11EdgeS004G028082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P04LogP5 := by
  have hBridge1 : q11EdgeS004G028082P04LogP5 = N3.frac (112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249) (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401) := rfl
  have hBridge2 : q11EdgeS004G028082P04LogP4 = N3.frac (11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401) (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121) := rfl
  have hBridge3 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt4 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge8 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge10 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge9.trans hBridge8
  have hInt11 : (783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11024680638706429150248272765568644582635460156342636595786586864126169482647057718658401 : Int) * (10246876559270253606649 : Int) * (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 : Int) = (112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249 : Int) * 783791383574343383284144325517796241092297401620985292587075929412945219854718750603161380807329121 * 5291150579867642147026681 := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogP4 * (q11EdgeS004G028082P04LogY ^ 2)) = N3.frac (112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249) (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249 : Int) * 4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 = (112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249 : Int) * 4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 := rfl
  have hBridge19 : (q11EdgeS004G028082P04LogP4 * (q11EdgeS004G028082P04LogY ^ 2)) = q11EdgeS004G028082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 4 q11EdgeS004G028082P04LogP4 q11EdgeS004G028082P04LogP5 q11EdgeS004G028082P04LogP4_exact hBridge19
theorem q11EdgeS004G028082P04LogP6_exact : (q11EdgeS004G028082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P04LogP6 := by
  have hBridge1 : q11EdgeS004G028082P04LogP6 = N3.frac (1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601) (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081) := rfl
  have hBridge2 : q11EdgeS004G028082P04LogP5 = N3.frac (112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249) (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401) := rfl
  have hBridge3 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hInt4 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge8 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge10 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge9.trans hBridge8
  have hInt11 : (4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112968541610201516647037128619502030507887282982049486530472470057657024747325117224111191903317665811853308249 : Int) * (10246876559270253606649 : Int) * (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 : Int) = (1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601 : Int) * 4147158233694648520874175334576098005319064861106062733636127758318591482568961426156875935554567202438709639681383135277401 * 5291150579867642147026681 := rfl
  have hBridge15 : (q11EdgeS004G028082P04LogP5 * (q11EdgeS004G028082P04LogY ^ 2)) = N3.frac (1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601) (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601 : Int) * 21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 = (1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601 : Int) * 21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 := rfl
  have hBridge19 : (q11EdgeS004G028082P04LogP5 * (q11EdgeS004G028082P04LogY ^ 2)) = q11EdgeS004G028082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04LogY ^ 2) 5 q11EdgeS004G028082P04LogP5 q11EdgeS004G028082P04LogP6 q11EdgeS004G028082P04LogP5_exact hBridge19
def q11EdgeS004G028082P04LogPositive : QI := ⟨((858958104957 : Rat) / 1099511627776), ((858958104959 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P04LogPositive_exact : logPos q11EdgeS004G028082P04LogArgument q11EdgeS004G028082P04LogK = q11EdgeS004G028082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P04LogArgument q11EdgeS004G028082P04LogK q11EdgeS004G028082P04LogDown q11EdgeS004G028082P04LogUp q11EdgeS004G028082P04LogY q11EdgeS004G028082P04LogH0 q11EdgeS004G028082P04LogP6 q11EdgeS004G028082P04LogPositive
    q11EdgeS004G028082P04LogDown_exact q11EdgeS004G028082P04LogUp_exact q11EdgeS004G028082P04LogY_exact q11EdgeS004G028082P04LogH0_exact q11EdgeS004G028082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P04LogDown = N3.frac (1200738484683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P04LogUp = N3.frac (300184621171) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G028082P04LogY = N3.frac (101226856907) (2300250112459) := rfl
  have hBridge7 : q11EdgeS004G028082P04LogH0 = N3.frac (1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068) (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315) := rfl
  have hBridge8 : q11EdgeS004G028082P04LogP6 = N3.frac (1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601) (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1200738484683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200738484682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2300250112459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2300250112458 rfl
  have hInt15 : (0 : Int) * 2300250112459 ≤ (101226856907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101226856907 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G028082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101226856907 : Int) * (1307199123276990507697676172590707058403136818535510048466794949659618176417548379742338145002613839446484280047238147293324068 : Int) * (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 : Int) = (132323658600915771048309947939262938878929222649837300974408887110104437500475451719927360933787408266627136300566691136613104787815137676 : Int) * 2300250112459 * 1306354843613814284075365230391470871675505431248409761095380243870356317009222849239415919699688668768193536499635687612381315 := rfl
  have hBridge21 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0) = N3.frac (132323658600915771048309947939262938878929222649837300974408887110104437500475451719927360933787408266627136300566691136613104787815137676) (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (132323658600915771048309947939262938878929222649837300974408887110104437500475451719927360933787408266627136300566691136613104787815137676 : Int) * (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 : Int) = (264647317201831542096619895878525877757858445299674601948817774220208875000950903439854721867574816533254272601133382273226209575630275352 : Int) * 1 * 3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) = N3.frac (264647317201831542096619895878525877757858445299674601948817774220208875000950903439854721867574816533254272601133382273226209575630275352) (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (50474937271325438294491165402993682112686410340620290777326473661253906083205130433167724907662581070197105995829488347762493074734097321945036915968451942333179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101226856907 : Int) * (1157574700960520192004807619819394984193406386746097868774144746289293876020134113552287382768859144973353134737688874400214592947601 : Int) * (50474937271325438294491165402993682112686410340620290777326473661253906083205130433167724907662581070197105995829488347762493074734097321945036915968451942333179 : Int) = (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107 : Int) * 2300250112459 * 21943238693016306104367089321584690401736207999899174140491359198233297254249214006110364957938071194626478652029268826954874498083193627652283336081 := rfl
  have hBridge31 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) = N3.frac (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107) (50474937271325438294491165402993682112686410340620290777326473661253906083205130433167724907662581070197105995829488347762493074734097321945036915968451942333179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2300250112459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (101226856907 : Int) * (101226856907 : Int) * (5291150579867642147026681 : Int) = (10246876559270253606649 : Int) * 2300250112459 * 2300250112459 := rfl
  have hBridge36 : (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) = N3.frac (10246876559270253606649) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G028082P04LogY ^ 2) = (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogY) := pow_two q11EdgeS004G028082P04LogY
  have hBridge38 : (q11EdgeS004G028082P04LogY ^ 2) = N3.frac (10246876559270253606649) (5291150579867642147026681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5291150579867642147026681 - (10246876559270253606649 : Int) * 1) * (5291150579867642147026681 : Int) = (5280903703308371893420032 : Int) * 1 * 5291150579867642147026681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2)) = N3.frac (5280903703308371893420032) (5291150579867642147026681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (50474937271325438294491165402993682112686410340620290777326473661253906083205130433167724907662581070197105995829488347762493074734097321945036915968451942333179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5291150579867642147026681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50377187180159233177237086933489381547215134458648039076820149786670894019051566985268722993520031715911807534265507352051070382462602502966190857717222251429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5280903703308371893420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107 : Int) * 5291150579867642147026681 * (50377187180159233177237086933489381547215134458648039076820149786670894019051566985268722993520031715911807534265507352051070382462602502966190857717222251429888 : Int) = (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107 : Int) * 50474937271325438294491165402993682112686410340620290777326473661253906083205130433167724907662581070197105995829488347762493074734097321945036915968451942333179 * (5280903703308371893420032 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))) = N3.frac (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107) (50377187180159233177237086933489381547215134458648039076820149786670894019051566985268722993520031715911807534265507352051070382462602502966190857717222251429888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50377187180159233177237086933489381547215134458648039076820149786670894019051566985268722993520031715911807534265507352051070382462602502966190857717222251429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107 : Int) * (25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 : Int) = (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107 : Int) * 1 * 50377187180159233177237086933489381547215134458648039076820149786670894019051566985268722993520031715911807534265507352051070382462602502966190857717222251429888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2)))) = N3.frac (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107) (25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G028082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G028082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G028082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((300184621171 : Int) * 1099511627776 - (1200738484683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G028082P04LogUp - q11EdgeS004G028082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1200738484683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1200738484683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1200738484683 : Int) = (1 : Int) * 1099511627776 * (1200738484683 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G028082P04LogUp - q11EdgeS004G028082P04LogDown) / q11EdgeS004G028082P04LogDown) = N3.frac (1) (1200738484683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((264647317201831542096619895878525877757858445299674601948817774220208875000950903439854721867574816533254272601133382273226209575630275352 : Int) * 25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 - (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107 : Int) * 3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585) * (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) = (77643166526765417195132353510866265062928374892993021645143326665839202393263074394453514376386909519541031403078593624709388876976409145032369035713456573149103 : Int) * 3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 * 25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) = N3.frac (77643166526765417195132353510866265062928374892993021645143326665839202393263074394453514376386909519541031403078593624709388876976409145032369035713456573149103) (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G028082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((77643166526765417195132353510866265062928374892993021645143326665839202393263074394453514376386909519541031403078593624709388876976409145032369035713456573149103 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040) * (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 : Int) = (65681672911639720324151502421662783906442612941289342299042155083558074005198595840369018203207664597528811150756096739934535389044751883748796185385245398793986438626657020543 : Int) * 881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) + ((q11EdgeS004G028082P04LogK : Rat) * L2.lo)) = N3.frac (65681672911639720324151502421662783906442612941289342299042155083558074005198595840369018203207664597528811150756096739934535389044751883748796185385245398793986438626657020543) (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((264647317201831542096619895878525877757858445299674601948817774220208875000950903439854721867574816533254272601133382273226209575630275352 : Int) * 25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 + (117177648613293892932354826387521153248259475124047150303018013733932170413961514563506684358084842123855986098071922668796418050400057775930107 : Int) * 3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585) * (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) = (77643166526765425397567756441438770327766222019473749023306585349139723604524035769705443353692928965008936469017542294628415742010995960781632563717500888256593 : Int) * 3004942875934035664910299444039479317166004125984819845724561728988153963616865913503158871904683773841325183335563911642909913029540303585 * 25188593590079616588618543466744690773607567229324019538410074893335447009525783492634361496760015857955903767132753676025535191231301251483095428858611125714944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) = N3.frac (77643166526765425397567756441438770327766222019473749023306585349139723604524035769705443353692928965008936469017542294628415742010995960781632563717500888256593) (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1200738484683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((77643166526765425397567756441438770327766222019473749023306585349139723604524035769705443353692928965008936469017542294628415742010995960781632563717500888256593 : Int) * 1200738484683 + (1 : Int) * 881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040) * (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) = (77643166527499640871543784523733517400375874402768121951255719004170550729142693131918262580573681727179126408949722316998688521060191008987062886110332123451473 : Int) * 881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 * 1200738484683 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) + ((q11EdgeS004G028082P04LogUp - q11EdgeS004G028082P04LogDown) / q11EdgeS004G028082P04LogDown)) = N3.frac (77643166527499640871543784523733517400375874402768121951255719004170550729142693131918262580573681727179126408949722316998688521060191008987062886110332123451473) (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G028082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((77643166527499640871543784523733517400375874402768121951255719004170550729142693131918262580573681727179126408949722316998688521060191008987062886110332123451473 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040) * (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 : Int) = (65681672911709741350504673940801123799597629700314073408965389755280265722320098846229488865278909278875732848206518001466151244827587676539741961570278347679358442182913447297 : Int) * 881600775652786580601649021336064177076264853026340683844352621266740645333402422242202652386600555028456631849646378660893731693095543801908340010051389400023040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) + ((q11EdgeS004G028082P04LogUp - q11EdgeS004G028082P04LogDown) / q11EdgeS004G028082P04LogDown)) + ((q11EdgeS004G028082P04LogK : Rat) * L2.hi)) = N3.frac (65681672911709741350504673940801123799597629700314073408965389755280265722320098846229488865278909278875732848206518001466151244827587676539741961570278347679358442182913447297) (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (858958104957 : Int) * 84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 ≤ (65681672911639720324151502421662783906442612941289342299042155083558074005198595840369018203207664597528811150756096739934535389044751883748796185385245398793986438626657020543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46313722910460613664859232377372746843687804814093401493198117865042170697951155342419723662610841838054269573542130055709611322812072794288707928798133086464782602492201402368 rfl
  have hInt114 : (65681672911639720324151502421662783906442612941289342299042155083558074005198595840369018203207664597528811150756096739934535389044751883748796185385245398793986438626657020543 : Int) * 1099511627776 < ((858958104957 : Int)+1) * 84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37762278795928487420960872349043285668620778734103456325820496071071248389783298072707329825796346103349751865976453114312755362396776521536596103532512417535217397507798597631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) + ((q11EdgeS004G028082P04LogK : Rat) * L2.lo))) = N3.frac (858958104957) 1099511627776 := root129_rdn_cert (858958104957 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((858958104959 : Int)-1) * 84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 < (65681672911709741350504673940801123799597629700314073408965389755280265722320098846229488865278909278875732848206518001466151244827587676539741961570278347679358442182913447297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39226653868193322646957960504187111347221262178299483982687516083537050755539667114739333444339953627175918457569907365004289930491459926220756893616264047902747171644057321471 rfl
  have hInt118 : (65681672911709741350504673940801123799597629700314073408965389755280265722320098846229488865278909278875732848206518001466151244827587676539741961570278347679358442182913447297 : Int) * 1099511627776 ≤ (858958104959 : Int) * 84076001706389101085820104726416032512308583548196857819018613936113419087734453415127053488407187941404021439518583170022366685208849315825304032330645504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44849347838195778438862144222228921165087321369897373836331097852576368332194786300387720044067234314228102981948675805018076754717389389604547138714381456097252828355942678528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) + ((q11EdgeS004G028082P04LogUp - q11EdgeS004G028082P04LogDown) / q11EdgeS004G028082P04LogDown)) + ((q11EdgeS004G028082P04LogK : Rat) * L2.hi))) = N3.frac (858958104959) 1099511627776 := root129_rup_cert (858958104959 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G028082P04LogPositive.lo = N3.frac (858958104957) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G028082P04LogPositive.hi = N3.frac (858958104959) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (858958104957 : Int) * 1099511627776 = (858958104957 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) + ((q11EdgeS004G028082P04LogK : Rat) * L2.lo))) = q11EdgeS004G028082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (858958104959 : Int) * 1099511627776 = (858958104959 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P04LogY * q11EdgeS004G028082P04LogP6) / ((1 : Rat) - (q11EdgeS004G028082P04LogY ^ 2))))) + ((q11EdgeS004G028082P04LogUp - q11EdgeS004G028082P04LogDown) / q11EdgeS004G028082P04LogDown)) + ((q11EdgeS004G028082P04LogK : Rat) * L2.hi))) = q11EdgeS004G028082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G028082P04LogValue : QI := ⟨((858958104957 : Rat) / 1099511627776), ((858958104959 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P04LogValue_exact : logI q11EdgeS004G028082P04LogArgument = q11EdgeS004G028082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P04LogArgument q11EdgeS004G028082P04LogK q11EdgeS004G028082P04LogPositive q11EdgeS004G028082P04LogValue q11EdgeS004G028082P04LogK_exact q11EdgeS004G028082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P04LogArgument = N3.frac (82726943340175281564988518361066479070396841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (82726943340175281564988518361066479070396841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82726943340175281564988518361066479070396840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P04LogPositive.lo = N3.frac (858958104957) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082P04LogPositive.hi = N3.frac (858958104959) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082P04LogValue.lo = N3.frac (858958104957) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082P04LogValue.hi = N3.frac (858958104959) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (858958104957 : Int) * 1099511627776 = (858958104957 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082P04LogPositive.lo = q11EdgeS004G028082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (858958104959 : Int) * 1099511627776 = (858958104959 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082P04LogPositive.hi = q11EdgeS004G028082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P04AtanMagnitude : Rat := ((7242828640072813337971 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082P04AtanReduced : Rat := ((5501670349150000000000 : Rat) / 7242828640072813337971)
def q11EdgeS004G028082P04AtanRatio : Rat := ((278195476381559986087 : Rat) / 45476325607741253351884)
def q11EdgeS004G028082P04AtanDown : Rat := ((3363059317 : Rat) / 549755813888)
def q11EdgeS004G028082P04AtanUp : Rat := ((6726118635 : Rat) / 1099511627776)
def q11EdgeS004G028082P04AtanIndex : Nat := 3
theorem q11EdgeS004G028082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P04AtanArgument = q11EdgeS004G028082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P04AtanArgument = N3.frac (7242828640072813337971) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (7242828640072813337971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7242828640072813337971 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P04AtanMagnitude = N3.frac (7242828640072813337971) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7242828640072813337971 : Int) * 5501670349150000000000 = (7242828640072813337971 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P04AtanArgument = q11EdgeS004G028082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P04AtanMagnitude = q11EdgeS004G028082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P04AtanMagnitude = N3.frac (7242828640072813337971) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (7242828640072813337971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1741158290922813337970 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (7242828640072813337971 : Int) = (5501670349150000000000 : Int) * 1 * (7242828640072813337971 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082P04AtanMagnitude) = N3.frac (5501670349150000000000) (7242828640072813337971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082P04AtanReduced = N3.frac (5501670349150000000000) (7242828640072813337971) := rfl
  have hInt14 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 7242828640072813337971 = (5501670349150000000000 : Int) * 7242828640072813337971 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082P04AtanMagnitude) = q11EdgeS004G028082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082P04AtanIndex_exact : atIdx q11EdgeS004G028082P04AtanReduced = q11EdgeS004G028082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P04AtanReduced = N3.frac (5501670349150000000000) (7242828640072813337971) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7242828640072813337971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7242828640072813337970 rfl
  have hInt12 : (1 : Int) * 7242828640072813337971 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36770534153127186662029 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7242828640072813337971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7242828640072813337970 rfl
  have hInt24 : (3 : Int) * 7242828640072813337971 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22284876872981559986087 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7242828640072813337971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7242828640072813337970 rfl
  have hInt36 : (5 : Int) * 7242828640072813337971 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7799219592835933310145 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G028082P04AtanIndex]
theorem q11EdgeS004G028082P04AtanRatio_exact : (q11EdgeS004G028082P04AtanReduced - (q11EdgeS004G028082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P04AtanReduced * ((q11EdgeS004G028082P04AtanIndex : Rat) / 4)) = q11EdgeS004G028082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P04AtanReduced = N3.frac (5501670349150000000000) (7242828640072813337971) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G028082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28971314560291253351884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (3 : Int) * 7242828640072813337971) * (28971314560291253351884 : Int) = (278195476381559986087 : Int) * 7242828640072813337971 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082P04AtanReduced - ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (278195476381559986087) (28971314560291253351884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (3 : Int) * (7242828640072813337971 : Int) = (4126252761862500000000 : Int) * 7242828640072813337971 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082P04AtanReduced * ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4126252761862500000000) (7242828640072813337971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7242828640072813337971 + (4126252761862500000000 : Int) * 1) * (7242828640072813337971 : Int) = (11369081401935313337971 : Int) * 1 * 7242828640072813337971 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P04AtanReduced * ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11369081401935313337971) (7242828640072813337971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28971314560291253351884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7242828640072813337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45476325607741253351884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11369081401935313337971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (278195476381559986087 : Int) * 7242828640072813337971 * (45476325607741253351884 : Int) = (278195476381559986087 : Int) * 28971314560291253351884 * (11369081401935313337971 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P04AtanReduced - ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P04AtanReduced * ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (278195476381559986087) (45476325607741253351884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P04AtanRatio = N3.frac (278195476381559986087) (45476325607741253351884) := rfl
  have hInt35 : (45476325607741253351884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45476325607741253351884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (278195476381559986087 : Int) * 45476325607741253351884 = (278195476381559986087 : Int) * 45476325607741253351884 := rfl
  have hBridge38 : ((q11EdgeS004G028082P04AtanReduced - ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P04AtanReduced * ((q11EdgeS004G028082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P04AtanDown_exact : rdn q11EdgeS004G028082P04AtanRatio = q11EdgeS004G028082P04AtanDown := by
  have hBridge1 : q11EdgeS004G028082P04AtanRatio = N3.frac (278195476381559986087) (45476325607741253351884) := rfl
  have hInt2 : 0 < (45476325607741253351884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6726118634 : Int) * 45476325607741253351884 ≤ (278195476381559986087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128963952083351346056 rfl
  have hInt4 : (278195476381559986087 : Int) * 1099511627776 < ((6726118634 : Int)+1) * 45476325607741253351884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45347361655657902005827 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P04AtanRatio) = N3.frac (6726118634) 1099511627776 := root129_rdn_cert (6726118634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6726118634 : Int) * 549755813888 = (3363059317 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P04AtanRatio) = q11EdgeS004G028082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P04AtanUp_exact : rup q11EdgeS004G028082P04AtanRatio = q11EdgeS004G028082P04AtanUp := by
  have hBridge1 : q11EdgeS004G028082P04AtanRatio = N3.frac (278195476381559986087) (45476325607741253351884) := rfl
  have hInt2 : 0 < (45476325607741253351884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6726118635 : Int)-1) * 45476325607741253351884 < (278195476381559986087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128963952083351346055 rfl
  have hInt4 : (278195476381559986087 : Int) * 1099511627776 ≤ (6726118635 : Int) * 45476325607741253351884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45347361655657902005828 rfl
  have hBridge5 : (rup q11EdgeS004G028082P04AtanRatio) = N3.frac (6726118635) 1099511627776 := root129_rup_cert (6726118635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P04AtanUp = N3.frac (6726118635) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6726118635 : Int) * 1099511627776 = (6726118635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P04AtanRatio) = q11EdgeS004G028082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P04AtanH0 : Rat := ((8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G028082P04AtanH1 : Rat := ((9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G028082P04AtanH2 : Rat := ((19131129496602755100005578001970455366276034414267430819777964476931409037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G028082P04AtanH3 : Rat := ((9042778180827823481639511227533752126131392119055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G028082P04AtanH4 : Rat := ((3324444212428503285883583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G028082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P04AtanP1 : Rat := ((11310167969660506489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G028082P04AtanP2 : Rat := ((127919899501934463631845170504011107121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G028082P04AtanP3 : Rat := ((1446795550028970147799346237083378251941372744030494608169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G028082P04AtanP4 : Rat := ((16363500688585013036747820570409861946969829844872089621540107241336136908641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G028082P04AtanP5 : Rat := ((185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G028082P04AtanP6 : Rat := ((2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G028082P04AtanH6_exact : hsum (-q11EdgeS004G028082P04AtanDown ^ 2) 6 0 = q11EdgeS004G028082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge8 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (-11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P04AtanH5_exact : hsum (-q11EdgeS004G028082P04AtanDown ^ 2) 5 1 = q11EdgeS004G028082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge8 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (-11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11310167969660506489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH6)) = q11EdgeS004G028082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P04AtanDown ^ 2) 5 0 q11EdgeS004G028082P04AtanH6 q11EdgeS004G028082P04AtanH5 q11EdgeS004G028082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea23a6508cddd239 : q11EdgeS004G028082P04AtanH4 = N3.frac (3324444212428503285883583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanH4_exact : hsum (-q11EdgeS004G028082P04AtanDown ^ 2) 4 2 = q11EdgeS004G028082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge8 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (-11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P04AtanH4 = N3.frac (3324444212428503285883583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea23a6508cddd239
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11310167969660506489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-11310167969660506489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH5) = N3.frac (-11310167969660506489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-11310167969660506489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324444212428503285883583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH5)) = N3.frac (3324444212428503285883583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324444212428503285883583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324444212428503285883583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH5)) = q11EdgeS004G028082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P04AtanDown ^ 2) 4 1 q11EdgeS004G028082P04AtanH5 q11EdgeS004G028082P04AtanH4 q11EdgeS004G028082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_458decfe71b2f6a6 : q11EdgeS004G028082P04AtanH3 = N3.frac (9042778180827823481639511227533752126131392119055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanH3_exact : hsum (-q11EdgeS004G028082P04AtanDown ^ 2) 3 3 = q11EdgeS004G028082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge8 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (-11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P04AtanH3 = N3.frac (9042778180827823481639511227533752126131392119055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_458decfe71b2f6a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P04AtanH4 = N3.frac (3324444212428503285883583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea23a6508cddd239
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11310167969660506489 : Int) * (3324444212428503285883583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-37600022448332106541239271178436855670070087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH4) = N3.frac (-37600022448332106541239271178436855670070087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-37600022448332106541239271178436855670070087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042778180827823481639511227533752126131392119055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH4)) = N3.frac (9042778180827823481639511227533752126131392119055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042778180827823481639511227533752126131392119055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042778180827823481639511227533752126131392119055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH4)) = q11EdgeS004G028082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P04AtanDown ^ 2) 3 2 q11EdgeS004G028082P04AtanH4 q11EdgeS004G028082P04AtanH3 q11EdgeS004G028082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_718bbd5f85c89710 : q11EdgeS004G028082P04AtanH2 = N3.frac (19131129496602755100005578001970455366276034414267430819777964476931409037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanH2_exact : hsum (-q11EdgeS004G028082P04AtanDown ^ 2) 2 4 = q11EdgeS004G028082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge8 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (-11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P04AtanH2 = N3.frac (19131129496602755100005578001970455366276034414267430819777964476931409037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_718bbd5f85c89710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P04AtanH3 = N3.frac (9042778180827823481639511227533752126131392119055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_458decfe71b2f6a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11310167969660506489 : Int) * (9042778180827823481639511227533752126131392119055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-102275340137543752713049652291837583687931317776142226510534288047895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH3) = N3.frac (-102275340137543752713049652291837583687931317776142226510534288047895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-102275340137543752713049652291837583687931317776142226510534288047895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131129496602755100005578001970455366276034414267430819777964476931409037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH3)) = N3.frac (19131129496602755100005578001970455366276034414267430819777964476931409037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131129496602755100005578001970455366276034414267430819777964476931409037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131129496602755100005578001970455366276034414267430819777964476931409037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH3)) = q11EdgeS004G028082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P04AtanDown ^ 2) 2 3 q11EdgeS004G028082P04AtanH3 q11EdgeS004G028082P04AtanH2 q11EdgeS004G028082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a48fe91d8dafb294 : q11EdgeS004G028082P04AtanH1 = N3.frac (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanH1_exact : hsum (-q11EdgeS004G028082P04AtanDown ^ 2) 1 5 = q11EdgeS004G028082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge8 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (-11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P04AtanH1 = N3.frac (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a48fe91d8dafb294
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P04AtanH2 = N3.frac (19131129496602755100005578001970455366276034414267430819777964476931409037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_718bbd5f85c89710
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11310167969660506489 : Int) * (19131129496602755100005578001970455366276034414267430819777964476931409037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-216376288055903810223639903238048791374496507800299365153587097756831396976539222329851741093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH2) = N3.frac (-216376288055903810223639903238048791374496507800299365153587097756831396976539222329851741093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-216376288055903810223639903238048791374496507800299365153587097756831396976539222329851741093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH2)) = N3.frac (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH2)) = q11EdgeS004G028082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P04AtanDown ^ 2) 1 4 q11EdgeS004G028082P04AtanH2 q11EdgeS004G028082P04AtanH1 q11EdgeS004G028082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6e5361863d24b96 : q11EdgeS004G028082P04AtanH0 = N3.frac (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanH0_exact : hsum (-q11EdgeS004G028082P04AtanDown ^ 2) 0 6 = q11EdgeS004G028082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge8 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (-11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P04AtanH0 = N3.frac (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6e5361863d24b96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P04AtanH1 = N3.frac (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a48fe91d8dafb294
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11310167969660506489 : Int) * (9636756383433237631995440698478920905763796297718504190044350541943898572027397817326581126429787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-108993333379328026639530068496187260849814176054271358824749150101799655355073725864729541212554759721084406716387843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH1) = N3.frac (-108993333379328026639530068496187260849814176054271358824749150101799655355073725864729541212554759721084406716387843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-108993333379328026639530068496187260849814176054271358824749150101799655355073725864729541212554759721084406716387843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH1)) = N3.frac (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P04AtanDown ^ 2)) * q11EdgeS004G028082P04AtanH1)) = q11EdgeS004G028082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P04AtanDown ^ 2) 0 5 q11EdgeS004G028082P04AtanH1 q11EdgeS004G028082P04AtanH0 q11EdgeS004G028082P04AtanH1_exact hBridge33
theorem q11EdgeS004G028082P04AtanP0_exact : (q11EdgeS004G028082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_89dcf93de01f8040 : q11EdgeS004G028082P04AtanP1 = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanP1_exact : (q11EdgeS004G028082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P04AtanP1 = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89dcf93de01f8040
  have hBridge2 : q11EdgeS004G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge10 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11310167969660506489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04AtanP0 * (q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11310167969660506489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (11310167969660506489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P04AtanP0 * (q11EdgeS004G028082P04AtanDown ^ 2)) = q11EdgeS004G028082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04AtanDown ^ 2) 0 q11EdgeS004G028082P04AtanP0 q11EdgeS004G028082P04AtanP1 q11EdgeS004G028082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fe88bb2d54e8007d : q11EdgeS004G028082P04AtanP2 = N3.frac (127919899501934463631845170504011107121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanP2_exact : (q11EdgeS004G028082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P04AtanP2 = N3.frac (127919899501934463631845170504011107121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe88bb2d54e8007d
  have hBridge2 : q11EdgeS004G028082P04AtanP1 = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89dcf93de01f8040
  have hBridge3 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge10 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11310167969660506489 : Int) * (11310167969660506489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (127919899501934463631845170504011107121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04AtanP1 * (q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (127919899501934463631845170504011107121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127919899501934463631845170504011107121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (127919899501934463631845170504011107121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P04AtanP1 * (q11EdgeS004G028082P04AtanDown ^ 2)) = q11EdgeS004G028082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04AtanDown ^ 2) 1 q11EdgeS004G028082P04AtanP1 q11EdgeS004G028082P04AtanP2 q11EdgeS004G028082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_73035979a219381e : q11EdgeS004G028082P04AtanP3 = N3.frac (1446795550028970147799346237083378251941372744030494608169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanP3_exact : (q11EdgeS004G028082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P04AtanP3 = N3.frac (1446795550028970147799346237083378251941372744030494608169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_73035979a219381e
  have hBridge2 : q11EdgeS004G028082P04AtanP2 = N3.frac (127919899501934463631845170504011107121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe88bb2d54e8007d
  have hBridge3 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge10 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127919899501934463631845170504011107121 : Int) * (11310167969660506489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1446795550028970147799346237083378251941372744030494608169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04AtanP2 * (q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (1446795550028970147799346237083378251941372744030494608169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1446795550028970147799346237083378251941372744030494608169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1446795550028970147799346237083378251941372744030494608169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P04AtanP2 * (q11EdgeS004G028082P04AtanDown ^ 2)) = q11EdgeS004G028082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04AtanDown ^ 2) 2 q11EdgeS004G028082P04AtanP2 q11EdgeS004G028082P04AtanP3 q11EdgeS004G028082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac9805cddd460d0b : q11EdgeS004G028082P04AtanP4 = N3.frac (16363500688585013036747820570409861946969829844872089621540107241336136908641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanP4_exact : (q11EdgeS004G028082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P04AtanP4 = N3.frac (16363500688585013036747820570409861946969829844872089621540107241336136908641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac9805cddd460d0b
  have hBridge2 : q11EdgeS004G028082P04AtanP3 = N3.frac (1446795550028970147799346237083378251941372744030494608169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_73035979a219381e
  have hBridge3 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge10 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1446795550028970147799346237083378251941372744030494608169 : Int) * (11310167969660506489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16363500688585013036747820570409861946969829844872089621540107241336136908641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04AtanP3 * (q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (16363500688585013036747820570409861946969829844872089621540107241336136908641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16363500688585013036747820570409861946969829844872089621540107241336136908641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16363500688585013036747820570409861946969829844872089621540107241336136908641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P04AtanP3 * (q11EdgeS004G028082P04AtanDown ^ 2)) = q11EdgeS004G028082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04AtanDown ^ 2) 3 q11EdgeS004G028082P04AtanP3 q11EdgeS004G028082P04AtanP4 q11EdgeS004G028082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4d0dd8ac453df8cd : q11EdgeS004G028082P04AtanP5 = N3.frac (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanP5_exact : (q11EdgeS004G028082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P04AtanP5 = N3.frac (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4d0dd8ac453df8cd
  have hBridge2 : q11EdgeS004G028082P04AtanP4 = N3.frac (16363500688585013036747820570409861946969829844872089621540107241336136908641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac9805cddd460d0b
  have hBridge3 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge10 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16363500688585013036747820570409861946969829844872089621540107241336136908641 : Int) * (11310167969660506489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04AtanP4 * (q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P04AtanP4 * (q11EdgeS004G028082P04AtanDown ^ 2)) = q11EdgeS004G028082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04AtanDown ^ 2) 4 q11EdgeS004G028082P04AtanP4 q11EdgeS004G028082P04AtanP5 q11EdgeS004G028082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef99718d6c85c67c : q11EdgeS004G028082P04AtanP6 = N3.frac (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanP6_exact : (q11EdgeS004G028082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P04AtanP6 = N3.frac (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef99718d6c85c67c
  have hBridge2 : q11EdgeS004G028082P04AtanP5 = N3.frac (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4d0dd8ac453df8cd
  have hBridge3 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3363059317 : Int) * (3363059317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11310167969660506489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P04AtanDown ^ 2) = (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanDown) := pow_two q11EdgeS004G028082P04AtanDown
  have hBridge10 : (q11EdgeS004G028082P04AtanDown ^ 2) = N3.frac (11310167969660506489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185073941359551856769238989484930460737693541326420293439404131939801723432968524978478780671449 : Int) * (11310167969660506489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P04AtanP5 * (q11EdgeS004G028082P04AtanDown ^ 2)) = N3.frac (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P04AtanP5 * (q11EdgeS004G028082P04AtanDown ^ 2)) = q11EdgeS004G028082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P04AtanDown ^ 2) 5 q11EdgeS004G028082P04AtanP5 q11EdgeS004G028082P04AtanP6 q11EdgeS004G028082P04AtanP5_exact hBridge19
def q11EdgeS004G028082P04AtanSeries : QI := ⟨((115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003 : Rat) / (45045 * 2 ^ 507)), ((115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G028082P04AtanShifted : QI := ⟨((1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G028082P04AtanPositive : QI := ⟨((1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G028082P04AtanValue : QI := ⟨((1012845839839 : Rat) / 1099511627776), ((1012845839841 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6f5ca7cf0c6b3c3a : q11EdgeS004G028082P04AtanSeries.lo = N3.frac (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61079de43fb83db2 : q11EdgeS004G028082P04AtanSeries.hi = N3.frac (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanSeries_exact : atser q11EdgeS004G028082P04AtanRatio = q11EdgeS004G028082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P04AtanRatio q11EdgeS004G028082P04AtanDown q11EdgeS004G028082P04AtanUp q11EdgeS004G028082P04AtanH0 q11EdgeS004G028082P04AtanP6 q11EdgeS004G028082P04AtanSeries
    q11EdgeS004G028082P04AtanDown_exact q11EdgeS004G028082P04AtanUp_exact q11EdgeS004G028082P04AtanH0_exact q11EdgeS004G028082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P04AtanDown = N3.frac (3363059317) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082P04AtanUp = N3.frac (6726118635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P04AtanH0 = N3.frac (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e6e5361863d24b96
  have hBridge7 : q11EdgeS004G028082P04AtanP6 = N3.frac (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef99718d6c85c67c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3363059317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3363059317 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3363059317 : Int) * (8737679900779060382088360402539351610153633166442363181725388796175429460391866351461362955142066337745556738723723128317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (29385335799278654576487840369013836891666127821804201241799332926425192013247148604300933251809179255787263365516951755614873379489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanH0) = N3.frac (29385335799278654576487840369013836891666127821804201241799332926425192013247148604300933251809179255787263365516951755614873379489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3363059317 : Int) * (2093217363583630261838712126906469233374472939079262887229419726469805846022208525497626186777442612599380841532561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7039614157106104260759830369673687742873868567734888454389220327607872069646055770591623808825060583735169327547379829920837 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanP6) = N3.frac (7039614157106104260759830369673687742873868567734888454389220327607872069646055770591623808825060583735169327547379829920837) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7039614157106104260759830369673687742873868567734888454389220327607872069646055770591623808825060583735169327547379829920837 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7039614157106104260759830369673687742873868567734888454389220327607872069646055770591623808825060583735169327547379829920837 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanP6) / (13 : Rat)) = N3.frac (7039614157106104260759830369673687742873868567734888454389220327607872069646055770591623808825060583735169327547379829920837) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((29385335799278654576487840369013836891666127821804201241799332926425192013247148604300933251809179255787263365516951755614873379489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7039614157106104260759830369673687742873868567734888454389220327607872069646055770591623808825060583735169327547379829920837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanH0) - ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanP6) / (13 : Rat))) = N3.frac (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((29385335799278654576487840369013836891666127821804201241799332926425192013247148604300933251809179255787263365516951755614873379489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7039614157106104260759830369673687742873868567734888454389220327607872069646055770591623808825060583735169327547379829920837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (115455246288830668297587733342359730804874084283119768323574577061106472207912323288803956859267998888298107268164570550744135095118317214597175776765778413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanH0) + ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanP6) / (13 : Rat))) = N3.frac (115455246288830668297587733342359730804874084283119768323574577061106472207912323288803956859267998888298107268164570550744135095118317214597175776765778413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6726118635 : Int) * 549755813888 - (3363059317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G028082P04AtanUp - q11EdgeS004G028082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((115455246288830668297587733342359730804874084283119768323574577061106472207912323288803956859267998888298107268164570550744135095118317214597175776765778413 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanH0) + ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P04AtanUp - q11EdgeS004G028082P04AtanDown)) = N3.frac (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082P04AtanSeries.lo = N3.frac (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f5ca7cf0c6b3c3a
  have hBridge52 : q11EdgeS004G028082P04AtanSeries.hi = N3.frac (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61079de43fb83db2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanH0) - ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanP6) / (13 : Rat))) = q11EdgeS004G028082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanH0) + ((q11EdgeS004G028082P04AtanDown * q11EdgeS004G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P04AtanUp - q11EdgeS004G028082P04AtanDown)) = q11EdgeS004G028082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aaaf4e7df27e1da2 : q11EdgeS004G028082P04AtanShifted.lo = N3.frac (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_131ab1ce992c1c99 : q11EdgeS004G028082P04AtanShifted.hi = N3.frac (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanShifted_exact : atanS q11EdgeS004G028082P04AtanReduced = q11EdgeS004G028082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P04AtanReduced q11EdgeS004G028082P04AtanRatio q11EdgeS004G028082P04AtanIndex q11EdgeS004G028082P04AtanSeries q11EdgeS004G028082P04AtanShifted
    q11EdgeS004G028082P04AtanIndex_exact q11EdgeS004G028082P04AtanRatio_exact q11EdgeS004G028082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P04AtanSeries.lo = N3.frac (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f5ca7cf0c6b3c3a
  have hBridge9 : q11EdgeS004G028082P04AtanSeries.hi = N3.frac (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61079de43fb83db2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (115455246288830668297587733293575204696128781756054143861735921002990563033509546299886659988945445445650940777964617555586465249833593774693833555414378003 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G028082P04AtanSeries.lo) = N3.frac (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (115455246305996093523293772168358760006050009117402678887093086032108758004582839643190717401055009192557750315148750740241664554142420493951856051621960173 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G028082P04AtanSeries.hi) = N3.frac (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P04AtanShifted.lo = N3.frac (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaaf4e7df27e1da2
  have hBridge21 : q11EdgeS004G028082P04AtanShifted.hi = N3.frac (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_131ab1ce992c1c99
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G028082P04AtanSeries.lo) = q11EdgeS004G028082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G028082P04AtanSeries.hi) = q11EdgeS004G028082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a54e441fda447eee : q11EdgeS004G028082P04AtanPositive.lo = N3.frac (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_634cc10faf2393b5 : q11EdgeS004G028082P04AtanPositive.hi = N3.frac (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P04AtanPositive_exact : atanP q11EdgeS004G028082P04AtanMagnitude = q11EdgeS004G028082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P04AtanMagnitude q11EdgeS004G028082P04AtanReduced q11EdgeS004G028082P04AtanShifted q11EdgeS004G028082P04AtanPositive
    q11EdgeS004G028082P04AtanReduced_exact q11EdgeS004G028082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P04AtanMagnitude = N3.frac (7242828640072813337971) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (7242828640072813337971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1741158290922813337970 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082P04AtanShifted.lo = N3.frac (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaaf4e7df27e1da2
  have hBridge24 : q11EdgeS004G028082P04AtanShifted.hi = N3.frac (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_131ab1ce992c1c99
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1169264591551305275972500468005614683622759282692837957496455253376595697968559816627507952561806946617834886150751592815645396519442097406450605867791865078529580597417053 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P04AtanShifted.hi) = N3.frac (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1169264591549668253453905762089575520580846395502235728081206211717001023265754824392150856670801642270942474641741932253340947846939184172285402107138408740233533435243427 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P04AtanShifted.lo) = N3.frac (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082P04AtanPositive.lo = N3.frac (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a54e441fda447eee
  have hBridge46 : q11EdgeS004G028082P04AtanPositive.hi = N3.frac (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_634cc10faf2393b5
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P04AtanShifted.hi) = q11EdgeS004G028082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P04AtanShifted.lo) = q11EdgeS004G028082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082P04AtanValue_exact : atanI q11EdgeS004G028082P04AtanArgument = q11EdgeS004G028082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P04AtanArgument q11EdgeS004G028082P04AtanMagnitude q11EdgeS004G028082P04AtanPositive q11EdgeS004G028082P04AtanValue
    q11EdgeS004G028082P04AtanMagnitude_exact q11EdgeS004G028082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P04AtanArgument = N3.frac (7242828640072813337971) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (7242828640072813337971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7242828640072813337971 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P04AtanPositive.lo = N3.frac (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a54e441fda447eee
  have hBridge10 : q11EdgeS004G028082P04AtanPositive.hi = N3.frac (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_634cc10faf2393b5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1012845839839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66294469735483106597632711975572782331669181100445943970138632693408047573942290094009383488751538758279141429115560540162425187735017916912337977958697478395831204708352 rfl
  have hInt13 : (1658051445858423353174590428950610713951634371351586671151955675172307763235627396825691015663276958592941093585314458748103287008357230646174366297566404470235668393323427 : Int) * 1099511627776 < ((1012845839839 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1733630822411510430203443092389651873571634541604752462307630650459550288107802892092476228191184408005169231209140584462403386837526304471847226539417302521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P04AtanPositive.lo) = N3.frac (1012845839839) 1099511627776 := root129_rdn_cert (1012845839839 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1012845839841 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66294481609715838775460317952157521987165731591164788295912769720331166297127877935604371082321905843126197085929236219653243370578657285262812478210746286329696782123007 rfl
  have hInt17 : (1658051445860060375702184761327384844677552637564015023846721235445428429969821235476812903232690988850765933152723799044224977544051424605352399118346167420475513378083933 : Int) * 1099511627776 ≤ (1012845839841 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1733630810537277698025615486413067133916137991114033617981856513432627169384617304250881240597614040920322175552326908782912568654682665103496752039165253713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G028082P04AtanPositive.hi) = N3.frac (1012845839841) 1099511627776 := root129_rup_cert (1012845839841 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P04AtanValue.lo = N3.frac (1012845839839) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G028082P04AtanValue.hi = N3.frac (1012845839841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1012845839839 : Int) * 1099511627776 = (1012845839839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P04AtanPositive.lo) = q11EdgeS004G028082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1012845839841 : Int) * 1099511627776 = (1012845839841 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P04AtanPositive.hi) = q11EdgeS004G028082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P04 : EV := ⟨⟨((58447235629 : Rat) / 549755813888), ((58447235631 : Rat) / 549755813888)⟩, ⟨((858958104957 : Rat) / 2199023255552), ((858958104959 : Rat) / 2199023255552)⟩, ⟨((1012845839839 : Rat) / 1099511627776), ((1012845839841 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082P04AtU_exact : edge q11EdgeS004G028082P04U q11EdgeS004G028082Y = q11EdgeS004G028082P04 := by
  refine q11Edge082_exact q11EdgeS004G028082P04U q11EdgeS004G028082Y q11EdgeS004G028082P04LogArgument q11EdgeS004G028082P04AtanArgument q11EdgeS004G028082P04LogValue q11EdgeS004G028082P04AtanValue q11EdgeS004G028082P04
    q11EdgeS004G028082P04LogArgument_exact q11EdgeS004G028082P04AtanArgument_exact q11EdgeS004G028082P04LogValue_exact q11EdgeS004G028082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P04U = N3.frac (7242828640072813337971) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (7242828640072813337971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7242828640072813337971 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P04LogValue.lo = N3.frac (858958104957) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082P04LogValue.hi = N3.frac (858958104959) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (858958104957 : Int) * (2199023255552 : Int) = (858958104957 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.lo) = N3.frac (858958104957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (858958104959 : Int) * (2199023255552 : Int) = (858958104959 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.hi) = N3.frac (858958104959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P04AtanValue.lo = N3.frac (1012845839839) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G028082P04AtanValue.hi = N3.frac (1012845839841) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((858958104957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1340065150595 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1340065150595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7242828640072813337971 : Int) * (-1340065150595 : Int) * (2706724208003339961610176299008000 : Int) = (-1941172450458590731502686549348549 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1941172450458590731502686549348549) (2706724208003339961610176299008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (1012845839839 : Int) * (10573141437513046725039751168 : Int) = (8706787383284618921541953125 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.lo) = N3.frac (8706787383284618921541953125) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1941172450458590731502686549348549 : Int) * 10573141437513046725039751168 + (8706787383284618921541953125 : Int) * 2706724208003339961610176299008000) * (2706724208003339961610176299008000 : Int) = (287765119662271712412053450651451 : Int) * 2706724208003339961610176299008000 * 10573141437513046725039751168 := rfl
  have hBridge57 : ((q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.lo)) = N3.frac (287765119662271712412053450651451) (2706724208003339961610176299008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((858958104959 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1340065150593 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1340065150593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7242828640072813337971 : Int) * (-1340065150593 : Int) * (13533621040016699808050881495040000 : Int) = (-9705862252278468000233287120066803 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9705862252278468000233287120066803) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (1012845839841 : Int) * (10573141437513046725039751168 : Int) = (8706787383301811641383046875 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.hi) = N3.frac (8706787383301811641383046875) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9705862252278468000233287120066803 : Int) * 10573141437513046725039751168 + (8706787383301811641383046875 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (1438825598347850900737012879933197 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.hi)) = N3.frac (1438825598347850900737012879933197) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2706724208003339961610176299008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (116894471258 : Int) * 2706724208003339961610176299008000 ≤ (287765119662271712412053450651451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1240557177732255983791106714238976 rfl
  have hInt80 : (287765119662271712412053450651451 : Int) * 1099511627776 < ((116894471258 : Int)+1) * 2706724208003339961610176299008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1466167030271083977819069584769023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.lo))) = N3.frac (116894471258) 1099511627776 := root129_rdn_cert (116894471258 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((116894471262 : Int)-1) * 13533621040016699808050881495040000 < (1438825598347850900737012879933197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5725673468432846359557085564239871 rfl
  have hInt84 : (1438825598347850900737012879933197 : Int) * 1099511627776 ≤ (116894471262 : Int) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7807947571583853448493795930800128 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.hi))) = N3.frac (116894471262) 1099511627776 := root129_rup_cert (116894471262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P04.g.lo = N3.frac (58447235629) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (116894471258 : Int) * 549755813888 = (58447235629 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.lo))) = q11EdgeS004G028082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P04.g.hi = N3.frac (58447235631) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (116894471262 : Int) * 549755813888 = (58447235631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P04AtanValue.hi))) = q11EdgeS004G028082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P04.l.lo = N3.frac (858958104957) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (858958104957 : Int) * 2199023255552 = (858958104957 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.lo) = q11EdgeS004G028082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P04.l.hi = N3.frac (858958104959) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (858958104959 : Int) * 2199023255552 = (858958104959 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P04LogValue.hi) = q11EdgeS004G028082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P04.a.lo = N3.frac (1012845839839) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1012845839839 : Int) * 1099511627776 = (1012845839839 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G028082P04AtanValue.lo = q11EdgeS004G028082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P04.a.hi = N3.frac (1012845839841) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1012845839841 : Int) * 1099511627776 = (1012845839841 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082P04AtanValue.hi = q11EdgeS004G028082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P04_exact : edge (q11EdgeS004G028082X - pinnedEdge 4) q11EdgeS004G028082Y = q11EdgeS004G028082P04 := by
  rw [q11EdgeS004G028082P04U_exact]
  exact q11EdgeS004G028082P04AtU_exact

end Li2Lean.P0.Q11Data
end
