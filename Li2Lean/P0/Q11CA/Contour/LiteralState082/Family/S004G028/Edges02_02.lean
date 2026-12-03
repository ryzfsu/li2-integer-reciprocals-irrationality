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
def q11EdgeS004G028082P02U : Rat := ((8781423219035040249221 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082P02LogArgument : Rat := ((107381770382524011382941399943863469791106841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082P02AtanArgument : Rat := ((8781423219035040249221 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082P02U_exact : q11EdgeS004G028082X - pinnedEdge 2 = q11EdgeS004G028082P02U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (16 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (8781423219035040249221 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 2) = N3.frac (8781423219035040249221) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P02U = N3.frac (8781423219035040249221) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8781423219035040249221 : Int) * 6154378315848907645000 = (8781423219035040249221 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 2) = q11EdgeS004G028082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P02LogArgument_exact : q11EdgeS004G028082P02U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P02LogArgument := by
  have hBridge1 : q11EdgeS004G028082P02U = N3.frac (8781423219035040249221) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8781423219035040249221 : Int) * (8781423219035040249221 : Int) * (37876372454591236829372080539739446025000000 : Int) = (77113393751807728477218899943863469791106841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082P02U * q11EdgeS004G028082P02U) = N3.frac (77113393751807728477218899943863469791106841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02U ^ 2) = (q11EdgeS004G028082P02U * q11EdgeS004G028082P02U) := pow_two q11EdgeS004G028082P02U
  have hBridge8 : (q11EdgeS004G028082P02U ^ 2) = N3.frac (77113393751807728477218899943863469791106841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((77113393751807728477218899943863469791106841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (107381770382524011382941399943863469791106841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P02U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (107381770382524011382941399943863469791106841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P02LogArgument = N3.frac (107381770382524011382941399943863469791106841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107381770382524011382941399943863469791106841 : Int) * 37876372454591236829372080539739446025000000 = (107381770382524011382941399943863469791106841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082P02U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P02AtanArgument_exact : q11EdgeS004G028082P02U / q11EdgeS004G028082Y = q11EdgeS004G028082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P02U = N3.frac (8781423219035040249221) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8781423219035040249221 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (8781423219035040249221 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P02U / q11EdgeS004G028082Y) = N3.frac (8781423219035040249221) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P02AtanArgument = N3.frac (8781423219035040249221) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8781423219035040249221 : Int) * 5501670349150000000000 = (8781423219035040249221 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P02U / q11EdgeS004G028082Y) = q11EdgeS004G028082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P02LogK : Int := 2
def q11EdgeS004G028082P02LogDown : Rat := ((389647613721 : Rat) / 549755813888)
def q11EdgeS004G028082P02LogUp : Rat := ((779295227443 : Rat) / 1099511627776)
def q11EdgeS004G028082P02LogY : Rat := ((-160108200167 : Rat) / 939403427609)
theorem q11EdgeS004G028082P02LogK_exact : logRed q11EdgeS004G028082P02LogArgument = q11EdgeS004G028082P02LogK := by
  have hBridge1 : q11EdgeS004G028082P02LogArgument = N3.frac (107381770382524011382941399943863469791106841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10883082796926255808645362871287886361134761 : Int) * 107381770382524011382941399943863469791106841 + (-30854187511081819923776840791347485190857078 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P02LogArgument.num = (107381770382524011382941399943863469791106841 : Int) ∧ q11EdgeS004G028082P02LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (10883082796926255808645362871287886361134761) (-30854187511081819923776840791347485190857078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 107381770382524011382941399943863469791106841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (107381770382524011382941399943863469791106841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 107381770382524011382941399943863469791106841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107381770382524011382941399943863469791106841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (107381770382524011382941399943863469791106841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P02LogArgument / pow2z (2 : Int)) = N3.frac (107381770382524011382941399943863469791106841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (151505489818364947317488322158957784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151505489818364947317488322158957784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (107381770382524011382941399943863469791106841 : Int) * 3 ≤ (4 : Int) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283876648125887755121129088804240727026679477 rfl
  have hBridge42 : (q11EdgeS004G028082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (151505489818364947317488322158957784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151505489818364947317488322158957784099999999 rfl
  have hInt45 : (2 : Int) * 151505489818364947317488322158957784100000000 ≤ (107381770382524011382941399943863469791106841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19134331510842139513847555513674841173320523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 107381770382524011382941399943863469791106841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G028082P02LogDown_exact : rdn (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK) = q11EdgeS004G028082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogArgument = N3.frac (107381770382524011382941399943863469791106841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107381770382524011382941399943863469791106841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (107381770382524011382941399943863469791106841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK) = N3.frac (107381770382524011382941399943863469791106841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151505489818364947317488322158957784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (779295227442 : Int) * 151505489818364947317488322158957784100000000 ≤ (107381770382524011382941399943863469791106841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43315050720641730053583854437454164439215616 rfl
  have hInt18 : (107381770382524011382941399943863469791106841 : Int) * 1099511627776 < ((779295227442 : Int)+1) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108190439097723217263904467721503619660784383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK)) = N3.frac (779295227442) 1099511627776 := root129_rdn_cert (779295227442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P02LogDown = N3.frac (389647613721) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779295227442 : Int) * 549755813888 = (389647613721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK)) = q11EdgeS004G028082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P02LogUp_exact : rup (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK) = q11EdgeS004G028082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogArgument = N3.frac (107381770382524011382941399943863469791106841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107381770382524011382941399943863469791106841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (107381770382524011382941399943863469791106841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK) = N3.frac (107381770382524011382941399943863469791106841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151505489818364947317488322158957784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((779295227443 : Int)-1) * 151505489818364947317488322158957784100000000 < (107381770382524011382941399943863469791106841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43315050720641730053583854437454164439215615 rfl
  have hInt18 : (107381770382524011382941399943863469791106841 : Int) * 1099511627776 ≤ (779295227443 : Int) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108190439097723217263904467721503619660784384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK)) = N3.frac (779295227443) 1099511627776 := root129_rup_cert (779295227443 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P02LogUp = N3.frac (779295227443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779295227443 : Int) * 1099511627776 = (779295227443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P02LogArgument / pow2z q11EdgeS004G028082P02LogK)) = q11EdgeS004G028082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P02LogY_exact : logCoordinate q11EdgeS004G028082P02LogDown = q11EdgeS004G028082P02LogY := by
  have hBridge1 : q11EdgeS004G028082P02LogDown = N3.frac (389647613721) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((389647613721 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160108200167 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P02LogDown - (1 : Rat)) = N3.frac (-160108200167) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((389647613721 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (939403427609 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P02LogDown + (1 : Rat)) = N3.frac (939403427609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-160108200167 : Int) * 549755813888 * (939403427609 : Int) = (-160108200167 : Int) * 549755813888 * (939403427609 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P02LogDown - (1 : Rat)) / (q11EdgeS004G028082P02LogDown + (1 : Rat))) = N3.frac (-160108200167) (939403427609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P02LogDown = ((q11EdgeS004G028082P02LogDown - (1 : Rat)) / (q11EdgeS004G028082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P02LogDown = N3.frac (-160108200167) (939403427609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt23 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-160108200167 : Int) * 939403427609 = (-160108200167 : Int) * 939403427609 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P02LogDown = q11EdgeS004G028082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P02LogH0 : Rat := ((1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108 : Rat) / 1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465)
def q11EdgeS004G028082P02LogH1 : Rat := ((712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787 : Rat) / 2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265)
def q11EdgeS004G028082P02LogH2 : Rat := ((486372641121222506551993424507352761345358722906140168627092259514708776288 : Rat) / 2381310800524610026645152001433346184210125848342597874196501518686243839065)
def q11EdgeS004G028082P02LogH3 : Rat := ((78881409595016231445100033751120519835458308010255 : Rat) / 539686800647165817012466518255557324449756389975573)
def q11EdgeS004G028082P02LogH4 : Rat := ((9937978519685359987476692 : Rat) / 87365401180550232642231219)
def q11EdgeS004G028082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P02LogP1 : Rat := ((25634635760716138827889 : Rat) / 882478799803537703456881)
def q11EdgeS004G028082P02LogP2 : Rat := ((657134550584586693613568544242090230764196321 : Rat) / 778768832102692376641365827208596427777426248161)
def q11EdgeS004G028082P02LogP3 : Rat := ((16845404850017774527747558519953355265874609675685888042068025996369 : Rat) / 687246984278386732076522944136607845370887690719364465857576195869045841)
def q11EdgeS004G028082P02LogP4 : Rat := ((431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041 : Rat) / 606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921)
def q11EdgeS004G028082P02LogP5 : Rat := ((11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449 : Rat) / 535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401)
def q11EdgeS004G028082P02LogP6 : Rat := ((283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161 : Rat) / 472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281)
theorem q11EdgeS004G028082P02LogH6_exact : hsum (q11EdgeS004G028082P02LogY ^ 2) 6 0 = q11EdgeS004G028082P02LogH6 := by
  have hBridge1 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt2 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge6 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge8 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P02LogH5_exact : hsum (q11EdgeS004G028082P02LogY ^ 2) 5 1 = q11EdgeS004G028082P02LogH5 := by
  have hBridge1 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt2 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge6 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge8 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25634635760716138827889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 882478799803537703456881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH6)) = q11EdgeS004G028082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 5 0 q11EdgeS004G028082P02LogH6 q11EdgeS004G028082P02LogH5 q11EdgeS004G028082P02LogH6_exact hBridge32
theorem q11EdgeS004G028082P02LogH4_exact : hsum (q11EdgeS004G028082P02LogY ^ 2) 4 2 = q11EdgeS004G028082P02LogH4 := by
  have hBridge1 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt2 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge6 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge8 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogH4 = N3.frac (9937978519685359987476692) (87365401180550232642231219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9707266797838914738025691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25634635760716138827889 : Int) * (1 : Int) * (9707266797838914738025691 : Int) = (25634635760716138827889 : Int) * 882478799803537703456881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH5) = N3.frac (25634635760716138827889) (9707266797838914738025691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9707266797838914738025691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87365401180550232642231219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9707266797838914738025691 + (25634635760716138827889 : Int) * 9) * (87365401180550232642231219 : Int) = (9937978519685359987476692 : Int) * 9 * 9707266797838914738025691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH5)) = N3.frac (9937978519685359987476692) (87365401180550232642231219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87365401180550232642231219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87365401180550232642231219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9937978519685359987476692 : Int) * 87365401180550232642231219 = (9937978519685359987476692 : Int) * 87365401180550232642231219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH5)) = q11EdgeS004G028082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 4 1 q11EdgeS004G028082P02LogH5 q11EdgeS004G028082P02LogH4 q11EdgeS004G028082P02LogH5_exact hBridge32
theorem q11EdgeS004G028082P02LogH3_exact : hsum (q11EdgeS004G028082P02LogY ^ 2) 3 3 = q11EdgeS004G028082P02LogH3 := by
  have hBridge1 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt2 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge6 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge8 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogH3 = N3.frac (78881409595016231445100033751120519835458308010255) (539686800647165817012466518255557324449756389975573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P02LogH4 = N3.frac (9937978519685359987476692) (87365401180550232642231219) := rfl
  have hInt19 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87365401180550232642231219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77098114378166545287495216893651046349965198567939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25634635760716138827889 : Int) * (9937978519685359987476692 : Int) * (77098114378166545287495216893651046349965198567939 : Int) = (254756459549955165372116693924210497927587063188 : Int) * 882478799803537703456881 * 87365401180550232642231219 := rfl
  have hBridge23 : ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH4) = N3.frac (254756459549955165372116693924210497927587063188) (77098114378166545287495216893651046349965198567939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77098114378166545287495216893651046349965198567939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539686800647165817012466518255557324449756389975573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77098114378166545287495216893651046349965198567939 + (254756459549955165372116693924210497927587063188 : Int) * 7) * (539686800647165817012466518255557324449756389975573 : Int) = (78881409595016231445100033751120519835458308010255 : Int) * 7 * 77098114378166545287495216893651046349965198567939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH4)) = N3.frac (78881409595016231445100033751120519835458308010255) (539686800647165817012466518255557324449756389975573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539686800647165817012466518255557324449756389975573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539686800647165817012466518255557324449756389975573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78881409595016231445100033751120519835458308010255 : Int) * 539686800647165817012466518255557324449756389975573 = (78881409595016231445100033751120519835458308010255 : Int) * 539686800647165817012466518255557324449756389975573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH4)) = q11EdgeS004G028082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 3 2 q11EdgeS004G028082P02LogH4 q11EdgeS004G028082P02LogH3 q11EdgeS004G028082P02LogH4_exact hBridge32
theorem q11EdgeS004G028082P02LogH2_exact : hsum (q11EdgeS004G028082P02LogY ^ 2) 2 4 = q11EdgeS004G028082P02LogH2 := by
  have hBridge1 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt2 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge6 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge8 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogH2 = N3.frac (486372641121222506551993424507352761345358722906140168627092259514708776288) (2381310800524610026645152001433346184210125848342597874196501518686243839065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P02LogH3 = N3.frac (78881409595016231445100033751120519835458308010255) (539686800647165817012466518255557324449756389975573) := rfl
  have hInt19 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (539686800647165817012466518255557324449756389975573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476262160104922005329030400286669236842025169668519574839300303737248767813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25634635760716138827889 : Int) * (78881409595016231445100033751120519835458308010255 : Int) * (476262160104922005329030400286669236842025169668519574839300303737248767813 : Int) = (2022096203260100244592604844136704900666710647524118757558391155492001695 : Int) * 882478799803537703456881 * 539686800647165817012466518255557324449756389975573 := rfl
  have hBridge23 : ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH3) = N3.frac (2022096203260100244592604844136704900666710647524118757558391155492001695) (476262160104922005329030400286669236842025169668519574839300303737248767813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476262160104922005329030400286669236842025169668519574839300303737248767813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2381310800524610026645152001433346184210125848342597874196501518686243839065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476262160104922005329030400286669236842025169668519574839300303737248767813 + (2022096203260100244592604844136704900666710647524118757558391155492001695 : Int) * 5) * (2381310800524610026645152001433346184210125848342597874196501518686243839065 : Int) = (486372641121222506551993424507352761345358722906140168627092259514708776288 : Int) * 5 * 476262160104922005329030400286669236842025169668519574839300303737248767813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH3)) = N3.frac (486372641121222506551993424507352761345358722906140168627092259514708776288) (2381310800524610026645152001433346184210125848342597874196501518686243839065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2381310800524610026645152001433346184210125848342597874196501518686243839065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2381310800524610026645152001433346184210125848342597874196501518686243839065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (486372641121222506551993424507352761345358722906140168627092259514708776288 : Int) * 2381310800524610026645152001433346184210125848342597874196501518686243839065 = (486372641121222506551993424507352761345358722906140168627092259514708776288 : Int) * 2381310800524610026645152001433346184210125848342597874196501518686243839065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH3)) = q11EdgeS004G028082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 2 3 q11EdgeS004G028082P02LogH3 q11EdgeS004G028082P02LogH2 q11EdgeS004G028082P02LogH3_exact hBridge32
theorem q11EdgeS004G028082P02LogH1_exact : hsum (q11EdgeS004G028082P02LogY ^ 2) 1 5 = q11EdgeS004G028082P02LogH1 := by
  have hBridge1 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt2 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge6 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge8 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogH1 = N3.frac (712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787) (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P02LogH2 = N3.frac (486372641121222506551993424507352761345358722906140168627092259514708776288) (2381310800524610026645152001433346184210125848342597874196501518686243839065) := rfl
  have hInt19 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2381310800524610026645152001433346184210125848342597874196501518686243839065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25634635760716138827889 : Int) * (486372641121222506551993424507352761345358722906140168627092259514708776288 : Int) * (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) = (12467985499120047294504394467765956672781609242009784632812734496696700503677333009886069836296032 : Int) * 882478799803537703456881 * 2381310800524610026645152001433346184210125848342597874196501518686243839065 := rfl
  have hBridge23 : ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH2) = N3.frac (12467985499120047294504394467765956672781609242009784632812734496696700503677333009886069836296032) (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 + (12467985499120047294504394467765956672781609242009784632812734496696700503677333009886069836296032 : Int) * 3) * (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) = (712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787 : Int) * 3 * 2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH2)) = N3.frac (712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787) (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787 : Int) * 2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 = (712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787 : Int) * 2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH2)) = q11EdgeS004G028082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 1 4 q11EdgeS004G028082P02LogH2 q11EdgeS004G028082P02LogH1 q11EdgeS004G028082P02LogH2_exact hBridge32
theorem q11EdgeS004G028082P02LogH0_exact : hsum (q11EdgeS004G028082P02LogY ^ 2) 0 6 = q11EdgeS004G028082P02LogH0 := by
  have hBridge1 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt2 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge6 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge8 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P02LogH0 = N3.frac (1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108) (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P02LogH1 = N3.frac (712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787) (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265) := rfl
  have hInt19 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25634635760716138827889 : Int) * (712953417901173193337098972145447359370865614013716432655187971434385627584063414821246582879914787 : Int) * (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) = (18276301182254212112907793607133346042097790102717774256317430500904265020454466957093320501977201702900451789602379094643 : Int) * 882478799803537703456881 * 2101456297206159438127783733033044208094252014315119944067125710813066781241158245434081539130856265 := rfl
  have hBridge23 : ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH1) = N3.frac (18276301182254212112907793607133346042097790102717774256317430500904265020454466957093320501977201702900451789602379094643) (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 + (18276301182254212112907793607133346042097790102717774256317430500904265020454466957093320501977201702900451789602379094643 : Int) * 1) * (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) = (1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108 : Int) * 1 * 1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH1)) = N3.frac (1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108) (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108 : Int) * 1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 = (1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108 : Int) * 1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P02LogY ^ 2) * q11EdgeS004G028082P02LogH1)) = q11EdgeS004G028082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 0 5 q11EdgeS004G028082P02LogH1 q11EdgeS004G028082P02LogH0 q11EdgeS004G028082P02LogH1_exact hBridge32
theorem q11EdgeS004G028082P02LogP0_exact : (q11EdgeS004G028082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P02LogP0 := by
  have hBridge1 : q11EdgeS004G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P02LogP1_exact : (q11EdgeS004G028082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P02LogP1 := by
  have hBridge1 : q11EdgeS004G028082P02LogP1 = N3.frac (25634635760716138827889) (882478799803537703456881) := rfl
  have hBridge2 : q11EdgeS004G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt4 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge8 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge10 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25634635760716138827889 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 1 * 882478799803537703456881 := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogP0 * (q11EdgeS004G028082P02LogY ^ 2)) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25634635760716138827889 : Int) * 882478799803537703456881 = (25634635760716138827889 : Int) * 882478799803537703456881 := rfl
  have hBridge19 : (q11EdgeS004G028082P02LogP0 * (q11EdgeS004G028082P02LogY ^ 2)) = q11EdgeS004G028082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 0 q11EdgeS004G028082P02LogP0 q11EdgeS004G028082P02LogP1 q11EdgeS004G028082P02LogP0_exact hBridge19
theorem q11EdgeS004G028082P02LogP2_exact : (q11EdgeS004G028082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P02LogP2 := by
  have hBridge1 : q11EdgeS004G028082P02LogP2 = N3.frac (657134550584586693613568544242090230764196321) (778768832102692376641365827208596427777426248161) := rfl
  have hBridge2 : q11EdgeS004G028082P02LogP1 = N3.frac (25634635760716138827889) (882478799803537703456881) := rfl
  have hBridge3 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt4 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge8 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge10 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge9.trans hBridge8
  have hInt11 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778768832102692376641365827208596427777426248161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25634635760716138827889 : Int) * (25634635760716138827889 : Int) * (778768832102692376641365827208596427777426248161 : Int) = (657134550584586693613568544242090230764196321 : Int) * 882478799803537703456881 * 882478799803537703456881 := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogP1 * (q11EdgeS004G028082P02LogY ^ 2)) = N3.frac (657134550584586693613568544242090230764196321) (778768832102692376641365827208596427777426248161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778768832102692376641365827208596427777426248161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778768832102692376641365827208596427777426248161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (657134550584586693613568544242090230764196321 : Int) * 778768832102692376641365827208596427777426248161 = (657134550584586693613568544242090230764196321 : Int) * 778768832102692376641365827208596427777426248161 := rfl
  have hBridge19 : (q11EdgeS004G028082P02LogP1 * (q11EdgeS004G028082P02LogY ^ 2)) = q11EdgeS004G028082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 1 q11EdgeS004G028082P02LogP1 q11EdgeS004G028082P02LogP2 q11EdgeS004G028082P02LogP1_exact hBridge19
theorem q11EdgeS004G028082P02LogP3_exact : (q11EdgeS004G028082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P02LogP3 := by
  have hBridge1 : q11EdgeS004G028082P02LogP3 = N3.frac (16845404850017774527747558519953355265874609675685888042068025996369) (687246984278386732076522944136607845370887690719364465857576195869045841) := rfl
  have hBridge2 : q11EdgeS004G028082P02LogP2 = N3.frac (657134550584586693613568544242090230764196321) (778768832102692376641365827208596427777426248161) := rfl
  have hBridge3 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt4 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge8 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge10 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge9.trans hBridge8
  have hInt11 : (778768832102692376641365827208596427777426248161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687246984278386732076522944136607845370887690719364465857576195869045841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (657134550584586693613568544242090230764196321 : Int) * (25634635760716138827889 : Int) * (687246984278386732076522944136607845370887690719364465857576195869045841 : Int) = (16845404850017774527747558519953355265874609675685888042068025996369 : Int) * 778768832102692376641365827208596427777426248161 * 882478799803537703456881 := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogP2 * (q11EdgeS004G028082P02LogY ^ 2)) = N3.frac (16845404850017774527747558519953355265874609675685888042068025996369) (687246984278386732076522944136607845370887690719364465857576195869045841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687246984278386732076522944136607845370887690719364465857576195869045841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687246984278386732076522944136607845370887690719364465857576195869045841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16845404850017774527747558519953355265874609675685888042068025996369 : Int) * 687246984278386732076522944136607845370887690719364465857576195869045841 = (16845404850017774527747558519953355265874609675685888042068025996369 : Int) * 687246984278386732076522944136607845370887690719364465857576195869045841 := rfl
  have hBridge19 : (q11EdgeS004G028082P02LogP2 * (q11EdgeS004G028082P02LogY ^ 2)) = q11EdgeS004G028082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 2 q11EdgeS004G028082P02LogP2 q11EdgeS004G028082P02LogP3 q11EdgeS004G028082P02LogP2_exact hBridge19
theorem q11EdgeS004G028082P02LogP4_exact : (q11EdgeS004G028082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P02LogP4 := by
  have hBridge1 : q11EdgeS004G028082P02LogP4 = N3.frac (431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041) (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921) := rfl
  have hBridge2 : q11EdgeS004G028082P02LogP3 = N3.frac (16845404850017774527747558519953355265874609675685888042068025996369) (687246984278386732076522944136607845370887690719364465857576195869045841) := rfl
  have hBridge3 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt4 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge8 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge10 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge9.trans hBridge8
  have hInt11 : (687246984278386732076522944136607845370887690719364465857576195869045841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16845404850017774527747558519953355265874609675685888042068025996369 : Int) * (25634635760716138827889 : Int) * (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 : Int) = (431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041 : Int) * 687246984278386732076522944136607845370887690719364465857576195869045841 * 882478799803537703456881 := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogP3 * (q11EdgeS004G028082P02LogY ^ 2)) = N3.frac (431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041) (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041 : Int) * 606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 = (431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041 : Int) * 606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 := rfl
  have hBridge19 : (q11EdgeS004G028082P02LogP3 * (q11EdgeS004G028082P02LogY ^ 2)) = q11EdgeS004G028082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 3 q11EdgeS004G028082P02LogP3 q11EdgeS004G028082P02LogP4 q11EdgeS004G028082P02LogP3_exact hBridge19
theorem q11EdgeS004G028082P02LogP5_exact : (q11EdgeS004G028082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P02LogP5 := by
  have hBridge1 : q11EdgeS004G028082P02LogP5 = N3.frac (11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449) (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401) := rfl
  have hBridge2 : q11EdgeS004G028082P02LogP4 = N3.frac (431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041) (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921) := rfl
  have hBridge3 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt4 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge8 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge10 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge9.trans hBridge8
  have hInt11 : (606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431825817572006728029222080779406371496334408327435717064144473843715074816083677029935041 : Int) * (25634635760716138827889 : Int) * (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 : Int) = (11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449 : Int) * 606480893854591468435146820500157058613059744391088006945779425920076993143191412823688755881921 * 882478799803537703456881 := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogP4 * (q11EdgeS004G028082P02LogY ^ 2)) = N3.frac (11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449) (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449 : Int) * 535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 = (11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449 : Int) * 535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 := rfl
  have hBridge19 : (q11EdgeS004G028082P02LogP4 * (q11EdgeS004G028082P02LogY ^ 2)) = q11EdgeS004G028082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 4 q11EdgeS004G028082P02LogP4 q11EdgeS004G028082P02LogP5 q11EdgeS004G028082P02LogP4_exact hBridge19
theorem q11EdgeS004G028082P02LogP6_exact : (q11EdgeS004G028082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P02LogP6 := by
  have hBridge1 : q11EdgeS004G028082P02LogP6 = N3.frac (283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161) (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281) := rfl
  have hBridge2 : q11EdgeS004G028082P02LogP5 = N3.frac (11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449) (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401) := rfl
  have hBridge3 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hInt4 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge8 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge10 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge9.trans hBridge8
  have hInt11 : (535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11069697545531847280146716714997848346201620487081528843993350278339793767858448782591933499209229073027549158449 : Int) * (25634635760716138827889 : Int) * (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 : Int) = (283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161 : Int) * 535206531312576624338689617358601665698793397459600980578790425754063340046406771562979526694407872663465282043550948401 * 882478799803537703456881 := rfl
  have hBridge15 : (q11EdgeS004G028082P02LogP5 * (q11EdgeS004G028082P02LogY ^ 2)) = N3.frac (283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161) (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161 : Int) * 472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 = (283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161 : Int) * 472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 := rfl
  have hBridge19 : (q11EdgeS004G028082P02LogP5 * (q11EdgeS004G028082P02LogY ^ 2)) = q11EdgeS004G028082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02LogY ^ 2) 5 q11EdgeS004G028082P02LogP5 q11EdgeS004G028082P02LogP6 q11EdgeS004G028082P02LogP5_exact hBridge19
def q11EdgeS004G028082P02LogPositive : QI := ⟨((1145760310767 : Rat) / 1099511627776), ((1145760311233 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P02LogPositive_exact : logPos q11EdgeS004G028082P02LogArgument q11EdgeS004G028082P02LogK = q11EdgeS004G028082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P02LogArgument q11EdgeS004G028082P02LogK q11EdgeS004G028082P02LogDown q11EdgeS004G028082P02LogUp q11EdgeS004G028082P02LogY q11EdgeS004G028082P02LogH0 q11EdgeS004G028082P02LogP6 q11EdgeS004G028082P02LogPositive
    q11EdgeS004G028082P02LogDown_exact q11EdgeS004G028082P02LogUp_exact q11EdgeS004G028082P02LogY_exact q11EdgeS004G028082P02LogH0_exact q11EdgeS004G028082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P02LogDown = N3.frac (389647613721) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082P02LogUp = N3.frac (779295227443) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P02LogY = N3.frac (-160108200167) (939403427609) := rfl
  have hBridge7 : q11EdgeS004G028082P02LogH0 = N3.frac (1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108) (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465) := rfl
  have hBridge8 : q11EdgeS004G028082P02LogP6 = N3.frac (283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161) (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (389647613721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389647613720 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (939403427609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939403427608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-160108200167 : Int) * 1 < (0 : Int) * 939403427609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160108200166 rfl
  have hBridge16 : q11EdgeS004G028082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082P02LogY) = N3.frac (160108200167) (939403427609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-160108200167) (939403427609))
  have hInt18 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-160108200167 : Int) * (1872766932180332215446467317754688117688416912300235171961826255738733738281253930422817380498100480481807654070506415304108 : Int) * (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 : Int) = (-299845342843667144091261558584091198149513508331914137313637744236693313823851194835891936100876473892260136479913333472567755841386036 : Int) * 939403427609 * 1854490630998078003333559524147554771646319122197517397705508825237829473260799463465724059996123278778907202280904036209465 := rfl
  have hBridge22 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0) = N3.frac (-299845342843667144091261558584091198149513508331914137313637744236693313823851194835891936100876473892260136479913333472567755841386036) (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-299845342843667144091261558584091198149513508331914137313637744236693313823851194835891936100876473892260136479913333472567755841386036 : Int) * (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 : Int) = (-599690685687334288182523117168182396299027016663828274627275488473386627647702389671783872201752947784520272959826666945135511682772072 : Int) * 1 * 1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) = N3.frac (-599690685687334288182523117168182396299027016663828274627275488473386627647702389671783872201752947784520272959826666945135511682772072) (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443688146193895324494203601646057108970865370110811000365977615009249841573923541341200016501595739808398800737299364877105746999370787890766463455354931129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160108200167 : Int) * (283767664561002360731850679669198793866827204289894582920594373580054773759009801594139780439201961560973594739063892575177995201184161 : Int) * (443688146193895324494203601646057108970865370110811000365977615009249841573923541341200016501595739808398800737299364877105746999370787890766463455354931129 : Int) = (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887 : Int) * 939403427609 * 472308417399737140087912073725614220132035253955275948452777533247713310530712099720705349067974160398717107356774254664104206965950663759397281 := rfl
  have hBridge32 : ((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) = N3.frac (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887) (443688146193895324494203601646057108970865370110811000365977615009249841573923541341200016501595739808398800737299364877105746999370787890766463455354931129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (939403427609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-160108200167 : Int) * (-160108200167 : Int) * (882478799803537703456881 : Int) = (25634635760716138827889 : Int) * 939403427609 * 939403427609 := rfl
  have hBridge37 : (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) = N3.frac (25634635760716138827889) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082P02LogY ^ 2) = (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogY) := pow_two q11EdgeS004G028082P02LogY
  have hBridge39 : (q11EdgeS004G028082P02LogY ^ 2) = N3.frac (25634635760716138827889) (882478799803537703456881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 882478799803537703456881 - (25634635760716138827889 : Int) * 1) * (882478799803537703456881 : Int) = (856844164042821564628992 : Int) * 1 * 882478799803537703456881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2)) = N3.frac (856844164042821564628992) (882478799803537703456881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (443688146193895324494203601646057108970865370110811000365977615009249841573923541341200016501595739808398800737299364877105746999370787890766463455354931129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (882478799803537703456881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (430799696044656641589707321978234041997369979853132227648942729411164089514120970381409083481336499380355393555318789067267451915374461933540240940312035328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (856844164042821564628992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887 : Int) * 882478799803537703456881 * (430799696044656641589707321978234041997369979853132227648942729411164089514120970381409083481336499380355393555318789067267451915374461933540240940312035328 : Int) = (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887 : Int) * 443688146193895324494203601646057108970865370110811000365977615009249841573923541341200016501595739808398800737299364877105746999370787890766463455354931129 * (856844164042821564628992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))) = N3.frac (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887) (430799696044656641589707321978234041997369979853132227648942729411164089514120970381409083481336499380355393555318789067267451915374461933540240940312035328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (430799696044656641589707321978234041997369979853132227648942729411164089514120970381409083481336499380355393555318789067267451915374461933540240940312035328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887 : Int) * (215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 : Int) = (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887 : Int) * 1 * 430799696044656641589707321978234041997369979853132227648942729411164089514120970381409083481336499380355393555318789067267451915374461933540240940312035328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2)))) = N3.frac (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887) (215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G028082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G028082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G028082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((779295227443 : Int) * 549755813888 - (389647613721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G028082P02LogUp - q11EdgeS004G028082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (779295227442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (389647613721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (779295227442 : Int) = (1 : Int) * 1099511627776 * (389647613721 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082P02LogUp - q11EdgeS004G028082P02LogDown) / q11EdgeS004G028082P02LogDown) = N3.frac (1) (779295227442) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-599690685687334288182523117168182396299027016663828274627275488473386627647702389671783872201752947784520272959826666945135511682772072 : Int) * 215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 - (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887 : Int) * 1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185) * (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) = (-85640244096147461694557917388667202512612378208280330863203974594278781264565056366707737817528774488326906810652121966948657048119939823903503700119867746389 : Int) * 1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 * 215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) = N3.frac (-85640244096147461694557917388667202512612378208280330863203974594278781264565056366707737817528774488326906810652121966948657048119939823903503700119867746389) (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-85640244096147461694557917388667202512612378208280330863203974594278781264565056366707737817528774488326906810652121966948657048119939823903503700119867746389 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920) * (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 : Int) = (24724152353448883495732705509149677599233326284438978973549273364317810826225421784604508025814228837676132128765455173674249421033811002045919296426162988763376678205225403 : Int) * 248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) + ((q11EdgeS004G028082P02LogK : Rat) * L2.lo)) = N3.frac (24724152353448883495732705509149677599233326284438978973549273364317810826225421784604508025814228837676132128765455173674249421033811002045919296426162988763376678205225403) (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-599690685687334288182523117168182396299027016663828274627275488473386627647702389671783872201752947784520272959826666945135511682772072 : Int) * 215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 + (45433530038455078154214689232831077832944941965647442977579503431769386115831440333349487660737178835343400081883579846628783551324959084817954887 : Int) * 1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185) * (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) = (-85640243991196007305726686852431270384772588414177514922558381316070128337177774439137110647491457992024023701008867777797587602407449820342848214190391957419 : Int) * 1742114855228371701022692745122839956360615471260587959714965022409815971792638029955289352247337767337020877914017954462374068888119185 * 215399848022328320794853660989117020998684989926566113824471364705582044757060485190704541740668249690177696777659394533633725957687230966770120470156017664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) = N3.frac (-85640243991196007305726686852431270384772588414177514922558381316070128337177774439137110647491457992024023701008867777797587602407449820342848214190391957419) (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779295227442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-85640243991196007305726686852431270384772588414177514922558381316070128337177774439137110647491457992024023701008867777797587602407449820342848214190391957419 : Int) * 779295227442 + (1 : Int) * 248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920) * (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) = (-85640243990876761382352537260229697900755135139928516068947891580359957019714987592919389523983240984658931868954332879420631194327547361104750166935984543659 : Int) * 248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 * 779295227442 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) + ((q11EdgeS004G028082P02LogUp - q11EdgeS004G028082P02LogDown) / q11EdgeS004G028082P02LogDown)) = N3.frac (-85640243990876761382352537260229697900755135139928516068947891580359957019714987592919389523983240984658931868954332879420631194327547361104750166935984543659) (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-85640243990876761382352537260229697900755135139928516068947891580359957019714987592919389523983240984658931868954332879420631194327547361104750166935984543659 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920) * (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 : Int) = (24724152363488279811565125264834442750533122868114046409077365304305870057772262225951462640161147251263559500087966154691584963078334781359144798454260208827848779253319237 : Int) * 248786824465789210518055978442430159253481163365183861467264426234947261694404860395263745710471828392155239778196600686346953481128751766619489143030200401920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) + ((q11EdgeS004G028082P02LogUp - q11EdgeS004G028082P02LogDown) / q11EdgeS004G028082P02LogDown)) + ((q11EdgeS004G028082P02LogK : Rat) * L2.hi)) = N3.frac (24724152363488279811565125264834442750533122868114046409077365304305870057772262225951462640161147251263559500087966154691584963078334781359144798454260208827848779253319237) (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1145760310767 : Int) * 23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 ≤ (24724152353448883495732705509149677599233326284438978973549273364317810826225421784604508025814228837676132128765455173674249421033811002045919296426162988763376678205225403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1364685598684544629602539876012919292857881793325569048575104150015780082977455709184701049217872044899136041323511624361587666104067697203735040147024747663125041515593728 rfl
  have hInt115 : (24724152353448883495732705509149677599233326284438978973549273364317810826225421784604508025814228837676132128765455173674249421033811002045919296426162988763376678205225403 : Int) * 1099511627776 < ((1145760310767 : Int)+1) * 23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22361474876644779188418850890362637581749315335464700943038706030166415742065732423603360637342933122504584793236558478935355376758705412863583794446767252336874958484406271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) + ((q11EdgeS004G028082P02LogK : Rat) * L2.lo))) = N3.frac (1145760310767) 1099511627776 := root129_rdn_cert (1145760310767 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1145760311233 : Int)-1) * 23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 < (24724152363488279811565125264834442750533122868114046409077365304305870057772262225951462640161147251263559500087966154691584963078334781359144798454260208827848779253319237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7133049679830215255512194541297236494768401209912326059810082046464945493031295963710604891423333933159778580896151899036700394338538615768440675101952237191532124844326911 rfl
  have hInt119 : (24724152363488279811565125264834442750533122868114046409077365304305870057772262225951462640161147251263559500087966154691584963078334781359144798454260208827848779253319237 : Int) * 1099511627776 ≤ (1145760311233 : Int) * 23726160475329323818021390766375556874607197128790269991613810180182195825043188132788061686560805167403720834560070103296943042862773110067318834593792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16593110795499108562509196225078320379838795918877943931803728133717250332011892169077456795137471234243942253663918204260242648524234494298878159491839762808467875155673088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) + ((q11EdgeS004G028082P02LogUp - q11EdgeS004G028082P02LogDown) / q11EdgeS004G028082P02LogDown)) + ((q11EdgeS004G028082P02LogK : Rat) * L2.hi))) = N3.frac (1145760311233) 1099511627776 := root129_rup_cert (1145760311233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082P02LogPositive.lo = N3.frac (1145760310767) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G028082P02LogPositive.hi = N3.frac (1145760311233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1145760310767 : Int) * 1099511627776 = (1145760310767 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) + ((q11EdgeS004G028082P02LogK : Rat) * L2.lo))) = q11EdgeS004G028082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1145760311233 : Int) * 1099511627776 = (1145760311233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082P02LogY * q11EdgeS004G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P02LogY) * q11EdgeS004G028082P02LogP6) / ((1 : Rat) - (q11EdgeS004G028082P02LogY ^ 2))))) + ((q11EdgeS004G028082P02LogUp - q11EdgeS004G028082P02LogDown) / q11EdgeS004G028082P02LogDown)) + ((q11EdgeS004G028082P02LogK : Rat) * L2.hi))) = q11EdgeS004G028082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082P02LogValue : QI := ⟨((1145760310767 : Rat) / 1099511627776), ((1145760311233 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P02LogValue_exact : logI q11EdgeS004G028082P02LogArgument = q11EdgeS004G028082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P02LogArgument q11EdgeS004G028082P02LogK q11EdgeS004G028082P02LogPositive q11EdgeS004G028082P02LogValue q11EdgeS004G028082P02LogK_exact q11EdgeS004G028082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P02LogArgument = N3.frac (107381770382524011382941399943863469791106841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (107381770382524011382941399943863469791106841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107381770382524011382941399943863469791106840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P02LogPositive.lo = N3.frac (1145760310767) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082P02LogPositive.hi = N3.frac (1145760311233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082P02LogValue.lo = N3.frac (1145760310767) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082P02LogValue.hi = N3.frac (1145760311233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1145760310767 : Int) * 1099511627776 = (1145760310767 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082P02LogPositive.lo = q11EdgeS004G028082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1145760311233 : Int) * 1099511627776 = (1145760311233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082P02LogPositive.hi = q11EdgeS004G028082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P02AtanMagnitude : Rat := ((8781423219035040249221 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082P02AtanReduced : Rat := ((5501670349150000000000 : Rat) / 8781423219035040249221)
def q11EdgeS004G028082P02AtanRatio : Rat := ((-4337588260505120747663 : Rat) / 51630703923590160996884)
def q11EdgeS004G028082P02AtanDown : Rat := ((-92371948599 : Rat) / 1099511627776)
def q11EdgeS004G028082P02AtanUp : Rat := ((-46185974299 : Rat) / 549755813888)
def q11EdgeS004G028082P02AtanIndex : Nat := 3
theorem q11EdgeS004G028082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P02AtanArgument = q11EdgeS004G028082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P02AtanArgument = N3.frac (8781423219035040249221) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (8781423219035040249221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8781423219035040249221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P02AtanMagnitude = N3.frac (8781423219035040249221) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8781423219035040249221 : Int) * 5501670349150000000000 = (8781423219035040249221 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P02AtanArgument = q11EdgeS004G028082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P02AtanMagnitude = q11EdgeS004G028082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P02AtanMagnitude = N3.frac (8781423219035040249221) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (8781423219035040249221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3279752869885040249220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (8781423219035040249221 : Int) = (5501670349150000000000 : Int) * 1 * (8781423219035040249221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082P02AtanMagnitude) = N3.frac (5501670349150000000000) (8781423219035040249221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082P02AtanReduced = N3.frac (5501670349150000000000) (8781423219035040249221) := rfl
  have hInt14 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 8781423219035040249221 = (5501670349150000000000 : Int) * 8781423219035040249221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082P02AtanMagnitude) = q11EdgeS004G028082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082P02AtanIndex_exact : atIdx q11EdgeS004G028082P02AtanReduced = q11EdgeS004G028082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P02AtanReduced = N3.frac (5501670349150000000000) (8781423219035040249221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8781423219035040249221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8781423219035040249220 rfl
  have hInt12 : (1 : Int) * 8781423219035040249221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35231939574164959750779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8781423219035040249221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8781423219035040249220 rfl
  have hInt24 : (3 : Int) * 8781423219035040249221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17669093136094879252337 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (8781423219035040249221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8781423219035040249220 rfl
  have hInt36 : (5 : Int) * 8781423219035040249221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106246698024798753895 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G028082P02AtanIndex]
theorem q11EdgeS004G028082P02AtanRatio_exact : (q11EdgeS004G028082P02AtanReduced - (q11EdgeS004G028082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P02AtanReduced * ((q11EdgeS004G028082P02AtanIndex : Rat) / 4)) = q11EdgeS004G028082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P02AtanReduced = N3.frac (5501670349150000000000) (8781423219035040249221) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G028082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35125692876140160996884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (3 : Int) * 8781423219035040249221) * (35125692876140160996884 : Int) = (-4337588260505120747663 : Int) * 8781423219035040249221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082P02AtanReduced - ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4337588260505120747663) (35125692876140160996884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (3 : Int) * (8781423219035040249221 : Int) = (4126252761862500000000 : Int) * 8781423219035040249221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082P02AtanReduced * ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4126252761862500000000) (8781423219035040249221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8781423219035040249221 + (4126252761862500000000 : Int) * 1) * (8781423219035040249221 : Int) = (12907675980897540249221 : Int) * 1 * 8781423219035040249221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P02AtanReduced * ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12907675980897540249221) (8781423219035040249221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35125692876140160996884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8781423219035040249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51630703923590160996884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12907675980897540249221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4337588260505120747663 : Int) * 8781423219035040249221 * (51630703923590160996884 : Int) = (-4337588260505120747663 : Int) * 35125692876140160996884 * (12907675980897540249221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P02AtanReduced - ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P02AtanReduced * ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4337588260505120747663) (51630703923590160996884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P02AtanRatio = N3.frac (-4337588260505120747663) (51630703923590160996884) := rfl
  have hInt35 : (51630703923590160996884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51630703923590160996884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4337588260505120747663 : Int) * 51630703923590160996884 = (-4337588260505120747663 : Int) * 51630703923590160996884 := rfl
  have hBridge38 : ((q11EdgeS004G028082P02AtanReduced - ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P02AtanReduced * ((q11EdgeS004G028082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P02AtanDown_exact : rdn q11EdgeS004G028082P02AtanRatio = q11EdgeS004G028082P02AtanDown := by
  have hBridge1 : q11EdgeS004G028082P02AtanRatio = N3.frac (-4337588260505120747663) (51630703923590160996884) := rfl
  have hInt2 : 0 < (51630703923590160996884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92371948599 : Int) * 51630703923590160996884 ≤ (-4337588260505120747663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30004329899928169278028 rfl
  have hInt4 : (-4337588260505120747663 : Int) * 1099511627776 < ((-92371948599 : Int)+1) * 51630703923590160996884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21626374023661991718855 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P02AtanRatio) = N3.frac (-92371948599) 1099511627776 := root129_rdn_cert (-92371948599 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92371948599 : Int) * 1099511627776 = (-92371948599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P02AtanRatio) = q11EdgeS004G028082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P02AtanUp_exact : rup q11EdgeS004G028082P02AtanRatio = q11EdgeS004G028082P02AtanUp := by
  have hBridge1 : q11EdgeS004G028082P02AtanRatio = N3.frac (-4337588260505120747663) (51630703923590160996884) := rfl
  have hInt2 : 0 < (51630703923590160996884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92371948598 : Int)-1) * 51630703923590160996884 < (-4337588260505120747663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30004329899928169278027 rfl
  have hInt4 : (-4337588260505120747663 : Int) * 1099511627776 ≤ (-92371948598 : Int) * 51630703923590160996884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21626374023661991718856 rfl
  have hBridge5 : (rup q11EdgeS004G028082P02AtanRatio) = N3.frac (-92371948598) 1099511627776 := root129_rup_cert (-92371948598 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P02AtanUp = N3.frac (-46185974299) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92371948598 : Int) * 549755813888 = (-46185974299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P02AtanRatio) = q11EdgeS004G028082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P02AtanH0 : Rat := ((141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G028082P02AtanH1 : Rat := ((116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G028082P02AtanH2 : Rat := ((19337870961544587827936741898799090729931387467608377111442672075286564811 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G028082P02AtanH3 : Rat := ((15988774928818980882132153639062009911076845171815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G028082P02AtanH4 : Rat := ((13221390823769134239202727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P02AtanP1 : Rat := ((8532576887976298062801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082P02AtanP2 : Rat := ((72804868349227287340910532068402985339965601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082P02AtanP3 : Rat := ((621213137008773848206593334837906758647430346676877705660277708401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082P02AtanP4 : Rat := ((5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082P02AtanP5 : Rat := ((45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082P02AtanP6 : Rat := ((385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082P02AtanH6_exact : hsum (-q11EdgeS004G028082P02AtanDown ^ 2) 6 0 = q11EdgeS004G028082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge8 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (-8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P02AtanH5_exact : hsum (-q11EdgeS004G028082P02AtanDown ^ 2) 5 1 = q11EdgeS004G028082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge8 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (-8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8532576887976298062801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH6)) = q11EdgeS004G028082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P02AtanDown ^ 2) 5 0 q11EdgeS004G028082P02AtanH6 q11EdgeS004G028082P02AtanH5 q11EdgeS004G028082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61cfe87b3ccf7420 : q11EdgeS004G028082P02AtanH4 = N3.frac (13221390823769134239202727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanH4_exact : hsum (-q11EdgeS004G028082P02AtanDown ^ 2) 4 2 = q11EdgeS004G028082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge8 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (-8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P02AtanH4 = N3.frac (13221390823769134239202727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61cfe87b3ccf7420
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8532576887976298062801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8532576887976298062801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH5) = N3.frac (-8532576887976298062801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8532576887976298062801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13221390823769134239202727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH5)) = N3.frac (13221390823769134239202727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13221390823769134239202727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13221390823769134239202727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH5)) = q11EdgeS004G028082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P02AtanDown ^ 2) 4 1 q11EdgeS004G028082P02AtanH5 q11EdgeS004G028082P02AtanH4 q11EdgeS004G028082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04d359f9576be43b : q11EdgeS004G028082P02AtanH3 = N3.frac (15988774928818980882132153639062009911076845171815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanH3_exact : hsum (-q11EdgeS004G028082P02AtanDown ^ 2) 3 3 = q11EdgeS004G028082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge8 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (-8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P02AtanH3 = N3.frac (15988774928818980882132153639062009911076845171815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04d359f9576be43b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P02AtanH4 = N3.frac (13221390823769134239202727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61cfe87b3ccf7420
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8532576887976298062801 : Int) * (13221390823769134239202727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12534725974421602586911360116729043591201828703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH4) = N3.frac (-12534725974421602586911360116729043591201828703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12534725974421602586911360116729043591201828703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15988774928818980882132153639062009911076845171815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH4)) = N3.frac (15988774928818980882132153639062009911076845171815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15988774928818980882132153639062009911076845171815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15988774928818980882132153639062009911076845171815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH4)) = q11EdgeS004G028082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P02AtanDown ^ 2) 3 2 q11EdgeS004G028082P02AtanH4 q11EdgeS004G028082P02AtanH3 q11EdgeS004G028082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1b33f210970a1b64 : q11EdgeS004G028082P02AtanH2 = N3.frac (19337870961544587827936741898799090729931387467608377111442672075286564811) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanH2_exact : hsum (-q11EdgeS004G028082P02AtanDown ^ 2) 2 4 = q11EdgeS004G028082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge8 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (-8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P02AtanH2 = N3.frac (19337870961544587827936741898799090729931387467608377111442672075286564811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b33f210970a1b64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P02AtanH3 = N3.frac (15988774928818980882132153639062009911076845171815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04d359f9576be43b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8532576887976298062801 : Int) * (15988774928818980882132153639062009911076845171815 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-19489350203527959495906121874602588834187079604686285578999227786450545 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH3) = N3.frac (-19489350203527959495906121874602588834187079604686285578999227786450545) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-19489350203527959495906121874602588834187079604686285578999227786450545 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19337870961544587827936741898799090729931387467608377111442672075286564811 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH3)) = N3.frac (19337870961544587827936741898799090729931387467608377111442672075286564811) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19337870961544587827936741898799090729931387467608377111442672075286564811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19337870961544587827936741898799090729931387467608377111442672075286564811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH3)) = q11EdgeS004G028082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P02AtanDown ^ 2) 2 3 q11EdgeS004G028082P02AtanH3 q11EdgeS004G028082P02AtanH2 q11EdgeS004G028082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1af8af0ea16d3a1f : q11EdgeS004G028082P02AtanH1 = N3.frac (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanH1_exact : hsum (-q11EdgeS004G028082P02AtanDown ^ 2) 1 5 = q11EdgeS004G028082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge8 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (-8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P02AtanH1 = N3.frac (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1af8af0ea16d3a1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P02AtanH2 = N3.frac (19337870961544587827936741898799090729931387467608377111442672075286564811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b33f210970a1b64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-8532576887976298062801 : Int) * (19337870961544587827936741898799090729931387467608377111442672075286564811 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-165001870829143341879046269086978260043397598469888950360947754685531415645435495008921234695611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH2) = N3.frac (-165001870829143341879046269086978260043397598469888950360947754685531415645435495008921234695611) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-165001870829143341879046269086978260043397598469888950360947754685531415645435495008921234695611 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH2)) = N3.frac (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH2)) = q11EdgeS004G028082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P02AtanDown ^ 2) 1 4 q11EdgeS004G028082P02AtanH2 q11EdgeS004G028082P02AtanH1 q11EdgeS004G028082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1219f2b73cf2b684 : q11EdgeS004G028082P02AtanH0 = N3.frac (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanH0_exact : hsum (-q11EdgeS004G028082P02AtanDown ^ 2) 0 6 = q11EdgeS004G028082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge8 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (-8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P02AtanH0 = N3.frac (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1219f2b73cf2b684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P02AtanH1 = N3.frac (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1af8af0ea16d3a1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-8532576887976298062801 : Int) * (116984281363162624506089055032064431523018555934206235496004445166165490670998923766236151077424847 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-332725791805279263451979353199428575388231841424021050627676173400148827769263911740378486857202543419898512029921272149 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH1) = N3.frac (-332725791805279263451979353199428575388231841424021050627676173400148827769263911740378486857202543419898512029921272149) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-332725791805279263451979353199428575388231841424021050627676173400148827769263911740378486857202543419898512029921272149 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH1)) = N3.frac (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P02AtanDown ^ 2)) * q11EdgeS004G028082P02AtanH1)) = q11EdgeS004G028082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P02AtanDown ^ 2) 0 5 q11EdgeS004G028082P02AtanH1 q11EdgeS004G028082P02AtanH0 q11EdgeS004G028082P02AtanH1_exact hBridge33
theorem q11EdgeS004G028082P02AtanP0_exact : (q11EdgeS004G028082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03cecccdb96a65f8 : q11EdgeS004G028082P02AtanP1 = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanP1_exact : (q11EdgeS004G028082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P02AtanP1 = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03cecccdb96a65f8
  have hBridge2 : q11EdgeS004G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge10 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8532576887976298062801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02AtanP0 * (q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8532576887976298062801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8532576887976298062801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P02AtanP0 * (q11EdgeS004G028082P02AtanDown ^ 2)) = q11EdgeS004G028082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02AtanDown ^ 2) 0 q11EdgeS004G028082P02AtanP0 q11EdgeS004G028082P02AtanP1 q11EdgeS004G028082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e66ad8427b36aae9 : q11EdgeS004G028082P02AtanP2 = N3.frac (72804868349227287340910532068402985339965601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanP2_exact : (q11EdgeS004G028082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P02AtanP2 = N3.frac (72804868349227287340910532068402985339965601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e66ad8427b36aae9
  have hBridge2 : q11EdgeS004G028082P02AtanP1 = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03cecccdb96a65f8
  have hBridge3 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge10 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8532576887976298062801 : Int) * (8532576887976298062801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (72804868349227287340910532068402985339965601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02AtanP1 * (q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (72804868349227287340910532068402985339965601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72804868349227287340910532068402985339965601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (72804868349227287340910532068402985339965601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P02AtanP1 * (q11EdgeS004G028082P02AtanDown ^ 2)) = q11EdgeS004G028082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02AtanDown ^ 2) 1 q11EdgeS004G028082P02AtanP1 q11EdgeS004G028082P02AtanP2 q11EdgeS004G028082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f44ac4af34da887 : q11EdgeS004G028082P02AtanP3 = N3.frac (621213137008773848206593334837906758647430346676877705660277708401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanP3_exact : (q11EdgeS004G028082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P02AtanP3 = N3.frac (621213137008773848206593334837906758647430346676877705660277708401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f44ac4af34da887
  have hBridge2 : q11EdgeS004G028082P02AtanP2 = N3.frac (72804868349227287340910532068402985339965601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e66ad8427b36aae9
  have hBridge3 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge10 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72804868349227287340910532068402985339965601 : Int) * (8532576887976298062801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (621213137008773848206593334837906758647430346676877705660277708401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02AtanP2 * (q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (621213137008773848206593334837906758647430346676877705660277708401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (621213137008773848206593334837906758647430346676877705660277708401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (621213137008773848206593334837906758647430346676877705660277708401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P02AtanP2 * (q11EdgeS004G028082P02AtanDown ^ 2)) = q11EdgeS004G028082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02AtanDown ^ 2) 2 q11EdgeS004G028082P02AtanP2 q11EdgeS004G028082P02AtanP3 q11EdgeS004G028082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b84483757ec775ff : q11EdgeS004G028082P02AtanP4 = N3.frac (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanP4_exact : (q11EdgeS004G028082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P02AtanP4 = N3.frac (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b84483757ec775ff
  have hBridge2 : q11EdgeS004G028082P02AtanP3 = N3.frac (621213137008773848206593334837906758647430346676877705660277708401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f44ac4af34da887
  have hBridge3 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge10 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (621213137008773848206593334837906758647430346676877705660277708401 : Int) * (8532576887976298062801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02AtanP3 * (q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P02AtanP3 * (q11EdgeS004G028082P02AtanDown ^ 2)) = q11EdgeS004G028082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02AtanDown ^ 2) 3 q11EdgeS004G028082P02AtanP3 q11EdgeS004G028082P02AtanP4 q11EdgeS004G028082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aa909454867517d9 : q11EdgeS004G028082P02AtanP5 = N3.frac (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanP5_exact : (q11EdgeS004G028082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P02AtanP5 = N3.frac (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa909454867517d9
  have hBridge2 : q11EdgeS004G028082P02AtanP4 = N3.frac (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b84483757ec775ff
  have hBridge3 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge10 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5300548855348317235665822797590582201133998271806875271059690200639012927014579863291201 : Int) * (8532576887976298062801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02AtanP4 * (q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P02AtanP4 * (q11EdgeS004G028082P02AtanDown ^ 2)) = q11EdgeS004G028082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02AtanDown ^ 2) 4 q11EdgeS004G028082P02AtanP4 q11EdgeS004G028082P02AtanP5 q11EdgeS004G028082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6ae43298b578e27 : q11EdgeS004G028082P02AtanP6 = N3.frac (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanP6_exact : (q11EdgeS004G028082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P02AtanP6 = N3.frac (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6ae43298b578e27
  have hBridge2 : q11EdgeS004G028082P02AtanP5 = N3.frac (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa909454867517d9
  have hBridge3 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92371948599 : Int) * (-92371948599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8532576887976298062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P02AtanDown ^ 2) = (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanDown) := pow_two q11EdgeS004G028082P02AtanDown
  have hBridge10 : (q11EdgeS004G028082P02AtanDown ^ 2) = N3.frac (8532576887976298062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45227340656734273558644551743834823160960966577206160723720506784481441652861893386483252523885389948448714001 : Int) * (8532576887976298062801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P02AtanP5 * (q11EdgeS004G028082P02AtanDown ^ 2)) = N3.frac (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P02AtanP5 * (q11EdgeS004G028082P02AtanDown ^ 2)) = q11EdgeS004G028082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P02AtanDown ^ 2) 5 q11EdgeS004G028082P02AtanP5 q11EdgeS004G028082P02AtanP6 q11EdgeS004G028082P02AtanP5_exact hBridge19
def q11EdgeS004G028082P02AtanSeries : QI := ⟨((-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817 : Rat) / (715 * 2 ^ 520)), ((-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G028082P02AtanShifted : QI := ⟨((130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343 : Rat) / (68187713623046875 * 2 ^ 520)), ((130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G028082P02AtanPositive : QI := ⟨((236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343 : Rat) / (68187713623046875 * 2 ^ 520)), ((236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G028082P02AtanValue : QI := ⟨((1111727419005 : Rat) / 1099511627776), ((1111727419007 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e0ba741ead9acec3 : q11EdgeS004G028082P02AtanSeries.lo = N3.frac (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09cdae1ebc147d76 : q11EdgeS004G028082P02AtanSeries.hi = N3.frac (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanSeries_exact : atser q11EdgeS004G028082P02AtanRatio = q11EdgeS004G028082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P02AtanRatio q11EdgeS004G028082P02AtanDown q11EdgeS004G028082P02AtanUp q11EdgeS004G028082P02AtanH0 q11EdgeS004G028082P02AtanP6 q11EdgeS004G028082P02AtanSeries
    q11EdgeS004G028082P02AtanDown_exact q11EdgeS004G028082P02AtanUp_exact q11EdgeS004G028082P02AtanH0_exact q11EdgeS004G028082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P02AtanDown = N3.frac (-92371948599) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P02AtanUp = N3.frac (-46185974299) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082P02AtanH0 = N3.frac (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1219f2b73cf2b684
  have hBridge7 : q11EdgeS004G028082P02AtanP6 = N3.frac (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6ae43298b578e27
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-92371948599 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92371948598 rfl
  have hBridge11 : q11EdgeS004G028082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-92371948599 : Int) * (141691017502974693167623575106966224512745586764183272155058588436335470383157001792890115943550378185554775946471190863531 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-13088275385724787686877521370761300017520429160945231949722699888874675854153465404959796633592785919323076648026398417880403955643069 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanH0) = N3.frac (-13088275385724787686877521370761300017520429160945231949722699888874675854153465404959796633592785919323076648026398417880403955643069) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G028082P02AtanDown) = N3.frac (92371948599) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-92371948599) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (92371948599 : Int) * (385905761592281628536036319648247229183786768372819387104127671154564022270695678007589936728705486748214618778222851621275985976801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35646867173860186986262758537745026814608924092310391294293164700622962849443392432888552367373645429715356420802381430527709191442106778451799 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G028082P02AtanDown) * q11EdgeS004G028082P02AtanP6) = N3.frac (35646867173860186986262758537745026814608924092310391294293164700622962849443392432888552367373645429715356420802381430527709191442106778451799) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (35646867173860186986262758537745026814608924092310391294293164700622962849443392432888552367373645429715356420802381430527709191442106778451799 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35646867173860186986262758537745026814608924092310391294293164700622962849443392432888552367373645429715356420802381430527709191442106778451799 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G028082P02AtanDown) * q11EdgeS004G028082P02AtanP6) / (13 : Rat)) = N3.frac (35646867173860186986262758537745026814608924092310391294293164700622962849443392432888552367373645429715356420802381430527709191442106778451799) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-13088275385724787686877521370761300017520429160945231949722699888874675854153465404959796633592785919323076648026398417880403955643069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35646867173860186986262758537745026814608924092310391294293164700622962849443392432888552367373645429715356420802381430527709191442106778451799 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanH0) - (((-q11EdgeS004G028082P02AtanDown) * q11EdgeS004G028082P02AtanP6) / (13 : Rat))) = N3.frac (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-13088275385724787686877521370761300017520429160945231949722699888874675854153465404959796633592785919323076648026398417880403955643069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35646867173860186986262758537745026814608924092310391294293164700622962849443392432888552367373645429715356420802381430527709191442106778451799 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-205695802624379144323296624554911010646701432729574245204067424370645883143379545694239411200750019940778985282790616960657297160722182949923589351104861774927 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanH0) + (((-q11EdgeS004G028082P02AtanDown) * q11EdgeS004G028082P02AtanP6) / (13 : Rat))) = N3.frac (-205695802624379144323296624554911010646701432729574245204067424370645883143379545694239411200750019940778985282790616960657297160722182949923589351104861774927) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-46185974299 : Int) * 1099511627776 - (-92371948599 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G028082P02AtanUp - q11EdgeS004G028082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-205695802624379144323296624554911010646701432729574245204067424370645883143379545694239411200750019940778985282790616960657297160722182949923589351104861774927 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanH0) + (((-q11EdgeS004G028082P02AtanDown) * q11EdgeS004G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P02AtanUp - q11EdgeS004G028082P02AtanDown)) = N3.frac (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G028082P02AtanSeries.lo = N3.frac (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0ba741ead9acec3
  have hBridge53 : q11EdgeS004G028082P02AtanSeries.hi = N3.frac (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cdae1ebc147d76
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanH0) - (((-q11EdgeS004G028082P02AtanDown) * q11EdgeS004G028082P02AtanP6) / (13 : Rat))) = q11EdgeS004G028082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G028082P02AtanDown * q11EdgeS004G028082P02AtanH0) + (((-q11EdgeS004G028082P02AtanDown) * q11EdgeS004G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P02AtanUp - q11EdgeS004G028082P02AtanDown)) = q11EdgeS004G028082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1c89e97dc89a8015 : q11EdgeS004G028082P02AtanShifted.lo = N3.frac (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f5cccea3e7e9589 : q11EdgeS004G028082P02AtanShifted.hi = N3.frac (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanShifted_exact : atanS q11EdgeS004G028082P02AtanReduced = q11EdgeS004G028082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P02AtanReduced q11EdgeS004G028082P02AtanRatio q11EdgeS004G028082P02AtanIndex q11EdgeS004G028082P02AtanSeries q11EdgeS004G028082P02AtanShifted
    q11EdgeS004G028082P02AtanIndex_exact q11EdgeS004G028082P02AtanRatio_exact q11EdgeS004G028082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P02AtanSeries.lo = N3.frac (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0ba741ead9acec3
  have hBridge9 : q11EdgeS004G028082P02AtanSeries.hi = N3.frac (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cdae1ebc147d76
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-205695802624383065478685749175479499550140584682523852185717578513688255391496614220152849973917637681539396383787885649863585422679540997934647982850491472817 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G028082P02AtanSeries.lo) = N3.frac (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-205695802622147094109820690109473168627399318820963997532061969997781585917247404900983278782364001077088588523411340704905491425351937647312898227110864299087 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G028082P02AtanSeries.hi) = N3.frac (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P02AtanShifted.lo = N3.frac (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c89e97dc89a8015
  have hBridge21 : q11EdgeS004G028082P02AtanShifted.hi = N3.frac (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5cccea3e7e9589
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G028082P02AtanSeries.lo) = q11EdgeS004G028082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G028082P02AtanSeries.hi) = q11EdgeS004G028082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a03dec766e9e0a77 : q11EdgeS004G028082P02AtanPositive.lo = N3.frac (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99e545768af93d42 : q11EdgeS004G028082P02AtanPositive.hi = N3.frac (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P02AtanPositive_exact : atanP q11EdgeS004G028082P02AtanMagnitude = q11EdgeS004G028082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P02AtanMagnitude q11EdgeS004G028082P02AtanReduced q11EdgeS004G028082P02AtanShifted q11EdgeS004G028082P02AtanPositive
    q11EdgeS004G028082P02AtanReduced_exact q11EdgeS004G028082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P02AtanMagnitude = N3.frac (8781423219035040249221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (8781423219035040249221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3279752869885040249220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082P02AtanShifted.lo = N3.frac (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c89e97dc89a8015
  have hBridge24 : q11EdgeS004G028082P02AtanShifted.hi = N3.frac (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5cccea3e7e9589
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (130993099331839265371082481581182606447684635659645719721251133983796993185111502755754120364142569866819773415687523658372493059452622958682634322981098199818449790424842977 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P02AtanShifted.hi) = N3.frac (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (130993099331626026524177800925750570629980692846036457948253332047103048143635469544443886019696549869882534442841204941525790728992069049631690865716243208488017354901421343 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P02AtanShifted.lo) = N3.frac (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082P02AtanPositive.lo = N3.frac (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a03dec766e9e0a77
  have hBridge46 : q11EdgeS004G028082P02AtanPositive.hi = N3.frac (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e545768af93d42
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P02AtanShifted.hi) = q11EdgeS004G028082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P02AtanShifted.lo) = q11EdgeS004G028082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082P02AtanValue_exact : atanI q11EdgeS004G028082P02AtanArgument = q11EdgeS004G028082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P02AtanArgument q11EdgeS004G028082P02AtanMagnitude q11EdgeS004G028082P02AtanPositive q11EdgeS004G028082P02AtanValue
    q11EdgeS004G028082P02AtanMagnitude_exact q11EdgeS004G028082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P02AtanArgument = N3.frac (8781423219035040249221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (8781423219035040249221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8781423219035040249221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P02AtanPositive.lo = N3.frac (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a03dec766e9e0a77
  have hBridge10 : q11EdgeS004G028082P02AtanPositive.hi = N3.frac (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e545768af93d42
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1111727419005 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 169393346142221667908669923229583732927070213530795742046024273320419992785302125876264311175844314524764016864653454540209262337851025572239019734183649602270137289348743168 rfl
  have hInt13 : (236647741596105130342774163305569750011512710593242003419824775963387406087661539349144386742204848410746525409675223871948605598638362682699965232235012024681310840244141343 : Int) * 1099511627776 < ((1111727419005 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64654082322352475797273140093589606456419692761283390402031059498453573657632104797889500425457832711524381050467090536949771505179780031073969988456734397729862710651256831 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P02AtanPositive.lo) = N3.frac (1111727419005) 1099511627776 := root129_rdn_cert (1111727419005 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1111727419007 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169804510629579556009617303851421768586507896533954996116721914044759629968505781064019742282897961059550560343823603126653500799260484066615203996921836012343061524430979071 rfl
  have hInt17 : (236647741596318369190849081103324656547746368723467131889740027431541746791377849224548988918865539561054533440528053324976749918674519317136703858715021044028308224380764897 : Int) * 1099511627776 ≤ (1111727419007 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64242917834994587696325759471751570796982009758124136331333418774113936474428449610134069318404186176737837571296941950505533043770321536697785725718547987656938475569020928 rfl
  have hBridge18 : (rup q11EdgeS004G028082P02AtanPositive.hi) = N3.frac (1111727419007) 1099511627776 := root129_rup_cert (1111727419007 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P02AtanValue.lo = N3.frac (1111727419005) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G028082P02AtanValue.hi = N3.frac (1111727419007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111727419005 : Int) * 1099511627776 = (1111727419005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P02AtanPositive.lo) = q11EdgeS004G028082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1111727419007 : Int) * 1099511627776 = (1111727419007 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P02AtanPositive.hi) = q11EdgeS004G028082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P02 : EV := ⟨⟨((121196964289 : Rat) / 549755813888), ((242393928913 : Rat) / 1099511627776)⟩, ⟨((1145760310767 : Rat) / 2199023255552), ((1145760311233 : Rat) / 2199023255552)⟩, ⟨((1111727419005 : Rat) / 1099511627776), ((1111727419007 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082P02AtU_exact : edge q11EdgeS004G028082P02U q11EdgeS004G028082Y = q11EdgeS004G028082P02 := by
  refine q11Edge082_exact q11EdgeS004G028082P02U q11EdgeS004G028082Y q11EdgeS004G028082P02LogArgument q11EdgeS004G028082P02AtanArgument q11EdgeS004G028082P02LogValue q11EdgeS004G028082P02AtanValue q11EdgeS004G028082P02
    q11EdgeS004G028082P02LogArgument_exact q11EdgeS004G028082P02AtanArgument_exact q11EdgeS004G028082P02LogValue_exact q11EdgeS004G028082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P02U = N3.frac (8781423219035040249221) (6154378315848907645000) := rfl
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
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (8781423219035040249221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8781423219035040249221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P02LogValue.lo = N3.frac (1145760310767) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082P02LogValue.hi = N3.frac (1145760311233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1145760310767 : Int) * (2199023255552 : Int) = (1145760310767 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.lo) = N3.frac (1145760310767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1145760311233 : Int) * (2199023255552 : Int) = (1145760311233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.hi) = N3.frac (1145760311233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P02AtanValue.lo = N3.frac (1111727419005) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G028082P02AtanValue.hi = N3.frac (1111727419007) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1145760310767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1053262944785 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1053262944785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8781423219035040249221 : Int) * (-1053262944785 : Int) * (2706724208003339961610176299008000 : Int) = (-1849829535816844111799102152452497 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1849829535816844111799102152452497) (2706724208003339961610176299008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (1111727419005 : Int) * (10573141437513046725039751168 : Int) = (9556809027307604211868359375 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.lo) = N3.frac (9556809027307604211868359375) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1849829535816844111799102152452497 : Int) * 10573141437513046725039751168 + (9556809027307604211868359375 : Int) * 2706724208003339961610176299008000) * (2706724208003339961610176299008000 : Int) = (596713575173902566439197847547503 : Int) * 2706724208003339961610176299008000 * 10573141437513046725039751168 := rfl
  have hBridge57 : ((q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.lo)) = N3.frac (596713575173902566439197847547503) (2706724208003339961610176299008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1145760311233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1053262944319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1053262944319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8781423219035040249221 : Int) * (-1053262944319 : Int) * (13533621040016699808050881495040000 : Int) = (-9249147674992077338925182006125499 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.hi) - (1 : Rat))) = N3.frac (-9249147674992077338925182006125499) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (1111727419007 : Int) * (10573141437513046725039751168 : Int) = (9556809027324796931709453125 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.hi) = N3.frac (9556809027324796931709453125) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9249147674992077338925182006125499 : Int) * 10573141437513046725039751168 + (9556809027324796931709453125 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (2983567879983662733662917993874501 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.hi)) = N3.frac (2983567879983662733662917993874501) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2706724208003339961610176299008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (242393928578 : Int) * 2706724208003339961610176299008000 ≤ (596713575173902566439197847547503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388950459996077788936988763619328 rfl
  have hInt80 : (596713575173902566439197847547503 : Int) * 1099511627776 < ((242393928578 : Int)+1) * 2706724208003339961610176299008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2317773748007262172673187535388671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.lo))) = N3.frac (242393928578) 1099511627776 := root129_rdn_cert (242393928578 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((242393928913 : Int)-1) * 13533621040016699808050881495040000 < (2983567879983662733662917993874501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5270980010775499947290950973259775 rfl
  have hInt84 : (2983567879983662733662917993874501 : Int) * 1099511627776 ≤ (242393928913 : Int) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8262641029241199860759930521780224 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.hi))) = N3.frac (242393928913) 1099511627776 := root129_rup_cert (242393928913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P02.g.lo = N3.frac (121196964289) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (242393928578 : Int) * 549755813888 = (121196964289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.lo))) = q11EdgeS004G028082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P02.g.hi = N3.frac (242393928913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (242393928913 : Int) * 1099511627776 = (242393928913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P02AtanValue.hi))) = q11EdgeS004G028082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P02.l.lo = N3.frac (1145760310767) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1145760310767 : Int) * 2199023255552 = (1145760310767 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.lo) = q11EdgeS004G028082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P02.l.hi = N3.frac (1145760311233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1145760311233 : Int) * 2199023255552 = (1145760311233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P02LogValue.hi) = q11EdgeS004G028082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P02.a.lo = N3.frac (1111727419005) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1111727419005 : Int) * 1099511627776 = (1111727419005 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G028082P02AtanValue.lo = q11EdgeS004G028082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P02.a.hi = N3.frac (1111727419007) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1111727419007 : Int) * 1099511627776 = (1111727419007 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082P02AtanValue.hi = q11EdgeS004G028082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P02_exact : edge (q11EdgeS004G028082X - pinnedEdge 2) q11EdgeS004G028082Y = q11EdgeS004G028082P02 := by
  rw [q11EdgeS004G028082P02U_exact]
  exact q11EdgeS004G028082P02AtU_exact

end Li2Lean.P0.Q11Data
end
