/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082F01U : Rat := ((782444281119291058589 : Rat) / 200862558245140805000)
def q11EdgeS002G005082F01LogArgument : Rat := ((613123721394952753249128315677284230670921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082F01AtanArgument : Rat := ((782444281119291058589 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082F01U_exact : q11EdgeS002G005082X + frequencyEdge 1 = q11EdgeS002G005082F01U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 2 + (3 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (782444281119291058589 : Int) * 200862558245140805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G005082X + frequencyEdge 1) = N3.frac (782444281119291058589) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082F01U = N3.frac (782444281119291058589) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (782444281119291058589 : Int) * 200862558245140805000 = (782444281119291058589 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X + frequencyEdge 1) = q11EdgeS002G005082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082F01LogArgument_exact : q11EdgeS002G005082F01U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082F01LogArgument := by
  have hBridge1 : q11EdgeS002G005082F01U = N3.frac (782444281119291058589) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (782444281119291058589 : Int) * (782444281119291058589 : Int) * (40345767304782582385052394276048025000000 : Int) = (612219053056284174149028315677284230670921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082F01U * q11EdgeS002G005082F01U) = N3.frac (612219053056284174149028315677284230670921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01U ^ 2) = (q11EdgeS002G005082F01U * q11EdgeS002G005082F01U) := pow_two q11EdgeS002G005082F01U
  have hBridge8 : (q11EdgeS002G005082F01U ^ 2) = N3.frac (612219053056284174149028315677284230670921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((612219053056284174149028315677284230670921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (613123721394952753249128315677284230670921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082F01U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (613123721394952753249128315677284230670921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082F01LogArgument = N3.frac (613123721394952753249128315677284230670921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (613123721394952753249128315677284230670921 : Int) * 40345767304782582385052394276048025000000 = (613123721394952753249128315677284230670921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082F01U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082F01AtanArgument_exact : q11EdgeS002G005082F01U / q11EdgeS002G005082Y = q11EdgeS002G005082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G005082F01U = N3.frac (782444281119291058589) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (782444281119291058589 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (782444281119291058589 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082F01U / q11EdgeS002G005082Y) = N3.frac (782444281119291058589) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082F01AtanArgument = N3.frac (782444281119291058589) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782444281119291058589 : Int) * 30077705010000000000 = (782444281119291058589 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082F01U / q11EdgeS002G005082Y) = q11EdgeS002G005082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082F01LogK : Int := 4
def q11EdgeS002G005082F01LogDown : Rat := ((522155657499 : Rat) / 549755813888)
def q11EdgeS002G005082F01LogUp : Rat := ((1044311314999 : Rat) / 1099511627776)
def q11EdgeS002G005082F01LogY : Rat := ((-27600156389 : Rat) / 1071911471387)
theorem q11EdgeS002G005082F01LogK_exact : logRed q11EdgeS002G005082F01LogArgument = q11EdgeS002G005082F01LogK := by
  have hBridge1 : q11EdgeS002G005082F01LogArgument = N3.frac (613123721394952753249128315677284230670921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3320354699439355847034160989334015952519 : Int) * 613123721394952753249128315677284230670921 + (50458532968095406878905696848774840642890 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082F01LogArgument.num = (613123721394952753249128315677284230670921 : Int) ∧ q11EdgeS002G005082F01LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (-3320354699439355847034160989334015952519) (50458532968095406878905696848774840642890) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 613123721394952753249128315677284230670921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (613123721394952753249128315677284230670921 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 613123721394952753249128315677284230670921 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (645532276876521318160838308416768400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (613123721394952753249128315677284230670921 : Int) * 1 * (645532276876521318160838308416768400000000 : Int) = (613123721394952753249128315677284230670921 : Int) * 40345767304782582385052394276048025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082F01LogArgument / pow2z (4 : Int)) = N3.frac (613123721394952753249128315677284230670921) (645532276876521318160838308416768400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (645532276876521318160838308416768400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645532276876521318160838308416768399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (613123721394952753249128315677284230670921 : Int) * 3 ≤ (4 : Int) * 645532276876521318160838308416768400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742757943321227012895968286635220907987237 rfl
  have hBridge42 : (q11EdgeS002G005082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (645532276876521318160838308416768400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645532276876521318160838308416768399999999 rfl
  have hInt45 : (2 : Int) * 645532276876521318160838308416768400000000 ≤ (613123721394952753249128315677284230670921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548306610431815623425708330198315892012763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G005082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 613123721394952753249128315677284230670921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G005082F01LogDown_exact : rdn (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK) = q11EdgeS002G005082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogArgument = N3.frac (613123721394952753249128315677284230670921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (645532276876521318160838308416768400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613123721394952753249128315677284230670921 : Int) * 1 * (645532276876521318160838308416768400000000 : Int) = (613123721394952753249128315677284230670921 : Int) * 40345767304782582385052394276048025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK) = N3.frac (613123721394952753249128315677284230670921) (645532276876521318160838308416768400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (645532276876521318160838308416768400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044311314998 : Int) * 645532276876521318160838308416768400000000 ≤ (613123721394952753249128315677284230670921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470213275236554494654665134387750099101696 rfl
  have hInt18 : (613123721394952753249128315677284230670921 : Int) * 1099511627776 < ((1044311314998 : Int)+1) * 645532276876521318160838308416768400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175319001639966823506173174029018300898303 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK)) = N3.frac (1044311314998) 1099511627776 := root129_rdn_cert (1044311314998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F01LogDown = N3.frac (522155657499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044311314998 : Int) * 549755813888 = (522155657499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK)) = q11EdgeS002G005082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F01LogUp_exact : rup (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK) = q11EdgeS002G005082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogArgument = N3.frac (613123721394952753249128315677284230670921) (40345767304782582385052394276048025000000) := rfl
  have hInt10 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (645532276876521318160838308416768400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613123721394952753249128315677284230670921 : Int) * 1 * (645532276876521318160838308416768400000000 : Int) = (613123721394952753249128315677284230670921 : Int) * 40345767304782582385052394276048025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK) = N3.frac (613123721394952753249128315677284230670921) (645532276876521318160838308416768400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (645532276876521318160838308416768400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044311314999 : Int)-1) * 645532276876521318160838308416768400000000 < (613123721394952753249128315677284230670921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470213275236554494654665134387750099101695 rfl
  have hInt18 : (613123721394952753249128315677284230670921 : Int) * 1099511627776 ≤ (1044311314999 : Int) * 645532276876521318160838308416768400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175319001639966823506173174029018300898304 rfl
  have hBridge19 : (rup (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK)) = N3.frac (1044311314999) 1099511627776 := root129_rup_cert (1044311314999 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082F01LogUp = N3.frac (1044311314999) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044311314999 : Int) * 1099511627776 = (1044311314999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082F01LogArgument / pow2z q11EdgeS002G005082F01LogK)) = q11EdgeS002G005082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082F01LogY_exact : logCoordinate q11EdgeS002G005082F01LogDown = q11EdgeS002G005082F01LogY := by
  have hBridge1 : q11EdgeS002G005082F01LogDown = N3.frac (522155657499) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522155657499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27600156389 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082F01LogDown - (1 : Rat)) = N3.frac (-27600156389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522155657499 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1071911471387 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082F01LogDown + (1 : Rat)) = N3.frac (1071911471387) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27600156389 : Int) * 549755813888 * (1071911471387 : Int) = (-27600156389 : Int) * 549755813888 * (1071911471387 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082F01LogDown - (1 : Rat)) / (q11EdgeS002G005082F01LogDown + (1 : Rat))) = N3.frac (-27600156389) (1071911471387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082F01LogDown = ((q11EdgeS002G005082F01LogDown - (1 : Rat)) / (q11EdgeS002G005082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082F01LogDown = N3.frac (-27600156389) (1071911471387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt23 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27600156389 : Int) * 1071911471387 = (-27600156389 : Int) * 1071911471387 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082F01LogDown = q11EdgeS002G005082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082F01LogH0 : Rat := ((6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132 : Rat) / 6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785)
def q11EdgeS002G005082F01LogH1 : Rat := ((2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107 : Rat) / 6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265)
def q11EdgeS002G005082F01LogH2 : Rat := ((1051701442558462203082590420906528051490459328189954260922971166291655932512 : Rat) / 5256016876633761130704639837571544659537021804557068362598114158463240935185)
def q11EdgeS002G005082F01LogH3 : Rat := ((130766012232987040389736860122817922087663310301695 : Rat) / 914890060409113860535960247311819107595301574115173)
def q11EdgeS002G005082F01LogH4 : Rat := ((12645792145095751834415348 : Rat) / 113750426046613288650673131)
def q11EdgeS002G005082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F01LogP1 : Rat := ((761768632697257519321 : Rat) / 1148994202491043319703769)
def q11EdgeS002G005082F01LogP2 : Rat := ((580291449761449237775911525993674688301041 : Rat) / 1320187677358028658782049418920373892633912805361)
def q11EdgeS002G005082F01LogP3 : Rat := ((442047824250688488941853638458732361864031629447763747721913161 : Rat) / 1516887987484490946812305869429017217759602252397422326868142614275105609)
def q11EdgeS002G005082F01LogP4 : Rat := ((336738166666244564637663415138857947914486072832731903005944148965220987591041683681 : Rat) / 1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321)
def q11EdgeS002G005082F01LogP5 : Rat := ((256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601 : Rat) / 2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849)
def q11EdgeS002G005082F01LogP6 : Rat := ((195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921 : Rat) / 2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881)
theorem q11EdgeS002G005082F01LogH6_exact : hsum (q11EdgeS002G005082F01LogY ^ 2) 6 0 = q11EdgeS002G005082F01LogH6 := by
  have hBridge1 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt2 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge6 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge8 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082F01LogH5_exact : hsum (q11EdgeS002G005082F01LogY ^ 2) 5 1 = q11EdgeS002G005082F01LogH5 := by
  have hBridge1 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt2 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge6 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge8 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (761768632697257519321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1148994202491043319703769 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH6)) = q11EdgeS002G005082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 5 0 q11EdgeS002G005082F01LogH6 q11EdgeS002G005082F01LogH5 q11EdgeS002G005082F01LogH6_exact hBridge32
theorem q11EdgeS002G005082F01LogH4_exact : hsum (q11EdgeS002G005082F01LogY ^ 2) 4 2 = q11EdgeS002G005082F01LogH4 := by
  have hBridge1 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt2 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge6 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge8 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogH4 = N3.frac (12645792145095751834415348) (113750426046613288650673131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12638936227401476516741459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (761768632697257519321 : Int) * (1 : Int) * (12638936227401476516741459 : Int) = (761768632697257519321 : Int) * 1148994202491043319703769 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH5) = N3.frac (761768632697257519321) (12638936227401476516741459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12638936227401476516741459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113750426046613288650673131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12638936227401476516741459 + (761768632697257519321 : Int) * 9) * (113750426046613288650673131 : Int) = (12645792145095751834415348 : Int) * 9 * 12638936227401476516741459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH5)) = N3.frac (12645792145095751834415348) (113750426046613288650673131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113750426046613288650673131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113750426046613288650673131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12645792145095751834415348 : Int) * 113750426046613288650673131 = (12645792145095751834415348 : Int) * 113750426046613288650673131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH5)) = q11EdgeS002G005082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 4 1 q11EdgeS002G005082F01LogH5 q11EdgeS002G005082F01LogH4 q11EdgeS002G005082F01LogH5_exact hBridge32
theorem q11EdgeS002G005082F01LogH3_exact : hsum (q11EdgeS002G005082F01LogY ^ 2) 3 3 = q11EdgeS002G005082F01LogH3 := by
  have hBridge1 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt2 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge6 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge8 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogH3 = N3.frac (130766012232987040389736860122817922087663310301695) (914890060409113860535960247311819107595301574115173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F01LogH4 = N3.frac (12645792145095751834415348) (113750426046613288650673131) := rfl
  have hInt19 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113750426046613288650673131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130698580058444837219422892473117015370757367730739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (761768632697257519321 : Int) * (12645792145095751834415348 : Int) * (130698580058444837219422892473117015370757367730739 : Int) = (9633167791743310044852521385843816700848938708 : Int) * 1148994202491043319703769 * 113750426046613288650673131 := rfl
  have hBridge23 : ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH4) = N3.frac (9633167791743310044852521385843816700848938708) (130698580058444837219422892473117015370757367730739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130698580058444837219422892473117015370757367730739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (914890060409113860535960247311819107595301574115173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130698580058444837219422892473117015370757367730739 + (9633167791743310044852521385843816700848938708 : Int) * 7) * (914890060409113860535960247311819107595301574115173 : Int) = (130766012232987040389736860122817922087663310301695 : Int) * 7 * 130698580058444837219422892473117015370757367730739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH4)) = N3.frac (130766012232987040389736860122817922087663310301695) (914890060409113860535960247311819107595301574115173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (914890060409113860535960247311819107595301574115173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (914890060409113860535960247311819107595301574115173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130766012232987040389736860122817922087663310301695 : Int) * 914890060409113860535960247311819107595301574115173 = (130766012232987040389736860122817922087663310301695 : Int) * 914890060409113860535960247311819107595301574115173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH4)) = q11EdgeS002G005082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 3 2 q11EdgeS002G005082F01LogH4 q11EdgeS002G005082F01LogH3 q11EdgeS002G005082F01LogH4_exact hBridge32
theorem q11EdgeS002G005082F01LogH2_exact : hsum (q11EdgeS002G005082F01LogY ^ 2) 2 4 = q11EdgeS002G005082F01LogH2 := by
  have hBridge1 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt2 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge6 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge8 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogH2 = N3.frac (1051701442558462203082590420906528051490459328189954260922971166291655932512) (5256016876633761130704639837571544659537021804557068362598114158463240935185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F01LogH3 = N3.frac (130766012232987040389736860122817922087663310301695) (914890060409113860535960247311819107595301574115173) := rfl
  have hInt19 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (914890060409113860535960247311819107595301574115173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1051203375326752226140927967514308931907404360911413672519622831692648187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (761768632697257519321 : Int) * (130766012232987040389736860122817922087663310301695 : Int) * (1051203375326752226140927967514308931907404360911413672519622831692648187037 : Int) = (99613446341995388332490678443823916610993455708117680669666919801549095 : Int) * 1148994202491043319703769 * 914890060409113860535960247311819107595301574115173 := rfl
  have hBridge23 : ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH3) = N3.frac (99613446341995388332490678443823916610993455708117680669666919801549095) (1051203375326752226140927967514308931907404360911413672519622831692648187037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1051203375326752226140927967514308931907404360911413672519622831692648187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5256016876633761130704639837571544659537021804557068362598114158463240935185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1051203375326752226140927967514308931907404360911413672519622831692648187037 + (99613446341995388332490678443823916610993455708117680669666919801549095 : Int) * 5) * (5256016876633761130704639837571544659537021804557068362598114158463240935185 : Int) = (1051701442558462203082590420906528051490459328189954260922971166291655932512 : Int) * 5 * 1051203375326752226140927967514308931907404360911413672519622831692648187037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH3)) = N3.frac (1051701442558462203082590420906528051490459328189954260922971166291655932512) (5256016876633761130704639837571544659537021804557068362598114158463240935185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5256016876633761130704639837571544659537021804557068362598114158463240935185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5256016876633761130704639837571544659537021804557068362598114158463240935185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1051701442558462203082590420906528051490459328189954260922971166291655932512 : Int) * 5256016876633761130704639837571544659537021804557068362598114158463240935185 = (1051701442558462203082590420906528051490459328189954260922971166291655932512 : Int) * 5256016876633761130704639837571544659537021804557068362598114158463240935185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH3)) = q11EdgeS002G005082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 2 3 q11EdgeS002G005082F01LogH3 q11EdgeS002G005082F01LogH2 q11EdgeS002G005082F01LogH3_exact hBridge32
theorem q11EdgeS002G005082F01LogH1_exact : hsum (q11EdgeS002G005082F01LogY ^ 2) 1 5 = q11EdgeS002G005082F01LogH1 := by
  have hBridge1 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt2 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge6 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge8 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogH1 = N3.frac (2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107) (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F01LogH2 = N3.frac (1051701442558462203082590420906528051490459328189954260922971166291655932512) (5256016876633761130704639837571544659537021804557068362598114158463240935185) := rfl
  have hInt19 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5256016876633761130704639837571544659537021804557068362598114158463240935185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (761768632697257519321 : Int) * (1051701442558462203082590420906528051490459328189954260922971166291655932512 : Int) * (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) = (801153169903493071370561619188177589817475768684037921358434515765044095997680753868570112064352 : Int) * 1148994202491043319703769 * 5256016876633761130704639837571544659537021804557068362598114158463240935185 := rfl
  have hBridge23 : ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH2) = N3.frac (801153169903493071370561619188177589817475768684037921358434515765044095997680753868570112064352) (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 + (801153169903493071370561619188177589817475768684037921358434515765044095997680753868570112064352 : Int) * 3) * (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) = (2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107 : Int) * 3 * 6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH2)) = N3.frac (2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107) (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107 : Int) * 6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 = (2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107 : Int) * 6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH2)) = q11EdgeS002G005082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 1 4 q11EdgeS002G005082F01LogH2 q11EdgeS002G005082F01LogH1 q11EdgeS002G005082F01LogH2_exact hBridge32
theorem q11EdgeS002G005082F01LogH0_exact : hsum (q11EdgeS002G005082F01LogY ^ 2) 0 6 = q11EdgeS002G005082F01LogH0 := by
  have hBridge1 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt2 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge6 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge8 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082F01LogH0 = N3.frac (6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132) (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082F01LogH1 = N3.frac (2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107) (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265) := rfl
  have hInt19 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (761768632697257519321 : Int) * (2013845459652327757122661462350518566165726782837791148096574866602355026978203270376342866355135107 : Int) * (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) = (1534084302262933800651999125428452752590475989870773699959765572670168799303423556939868873506608369713499761716617902347 : Int) * 1148994202491043319703769 * 6039132919447272792153872702193991165727727921207321330525649296259769948646616768867422888729212265 := rfl
  have hBridge23 : ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH1) = N3.frac (1534084302262933800651999125428452752590475989870773699959765572670168799303423556939868873506608369713499761716617902347) (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 + (1534084302262933800651999125428452752590475989870773699959765572670168799303423556939868873506608369713499761716617902347 : Int) * 1) * (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) = (6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132 : Int) * 1 * 6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH1)) = N3.frac (6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132) (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132 : Int) * 6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 = (6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132 : Int) * 6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082F01LogY ^ 2) * q11EdgeS002G005082F01LogH1)) = q11EdgeS002G005082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 0 5 q11EdgeS002G005082F01LogH1 q11EdgeS002G005082F01LogH0 q11EdgeS002G005082F01LogH1_exact hBridge32
theorem q11EdgeS002G005082F01LogP0_exact : (q11EdgeS002G005082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F01LogP0 := by
  have hBridge1 : q11EdgeS002G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082F01LogP1_exact : (q11EdgeS002G005082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F01LogP1 := by
  have hBridge1 : q11EdgeS002G005082F01LogP1 = N3.frac (761768632697257519321) (1148994202491043319703769) := rfl
  have hBridge2 : q11EdgeS002G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt4 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge8 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge10 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (761768632697257519321 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1 * 1148994202491043319703769 := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogP0 * (q11EdgeS002G005082F01LogY ^ 2)) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (761768632697257519321 : Int) * 1148994202491043319703769 = (761768632697257519321 : Int) * 1148994202491043319703769 := rfl
  have hBridge19 : (q11EdgeS002G005082F01LogP0 * (q11EdgeS002G005082F01LogY ^ 2)) = q11EdgeS002G005082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 0 q11EdgeS002G005082F01LogP0 q11EdgeS002G005082F01LogP1 q11EdgeS002G005082F01LogP0_exact hBridge19
theorem q11EdgeS002G005082F01LogP2_exact : (q11EdgeS002G005082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F01LogP2 := by
  have hBridge1 : q11EdgeS002G005082F01LogP2 = N3.frac (580291449761449237775911525993674688301041) (1320187677358028658782049418920373892633912805361) := rfl
  have hBridge2 : q11EdgeS002G005082F01LogP1 = N3.frac (761768632697257519321) (1148994202491043319703769) := rfl
  have hBridge3 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt4 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge8 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge10 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge9.trans hBridge8
  have hInt11 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320187677358028658782049418920373892633912805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (761768632697257519321 : Int) * (761768632697257519321 : Int) * (1320187677358028658782049418920373892633912805361 : Int) = (580291449761449237775911525993674688301041 : Int) * 1148994202491043319703769 * 1148994202491043319703769 := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogP1 * (q11EdgeS002G005082F01LogY ^ 2)) = N3.frac (580291449761449237775911525993674688301041) (1320187677358028658782049418920373892633912805361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320187677358028658782049418920373892633912805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320187677358028658782049418920373892633912805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (580291449761449237775911525993674688301041 : Int) * 1320187677358028658782049418920373892633912805361 = (580291449761449237775911525993674688301041 : Int) * 1320187677358028658782049418920373892633912805361 := rfl
  have hBridge19 : (q11EdgeS002G005082F01LogP1 * (q11EdgeS002G005082F01LogY ^ 2)) = q11EdgeS002G005082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 1 q11EdgeS002G005082F01LogP1 q11EdgeS002G005082F01LogP2 q11EdgeS002G005082F01LogP1_exact hBridge19
theorem q11EdgeS002G005082F01LogP3_exact : (q11EdgeS002G005082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F01LogP3 := by
  have hBridge1 : q11EdgeS002G005082F01LogP3 = N3.frac (442047824250688488941853638458732361864031629447763747721913161) (1516887987484490946812305869429017217759602252397422326868142614275105609) := rfl
  have hBridge2 : q11EdgeS002G005082F01LogP2 = N3.frac (580291449761449237775911525993674688301041) (1320187677358028658782049418920373892633912805361) := rfl
  have hBridge3 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt4 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge8 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge10 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge9.trans hBridge8
  have hInt11 : (1320187677358028658782049418920373892633912805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1516887987484490946812305869429017217759602252397422326868142614275105609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (580291449761449237775911525993674688301041 : Int) * (761768632697257519321 : Int) * (1516887987484490946812305869429017217759602252397422326868142614275105609 : Int) = (442047824250688488941853638458732361864031629447763747721913161 : Int) * 1320187677358028658782049418920373892633912805361 * 1148994202491043319703769 := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogP2 * (q11EdgeS002G005082F01LogY ^ 2)) = N3.frac (442047824250688488941853638458732361864031629447763747721913161) (1516887987484490946812305869429017217759602252397422326868142614275105609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1516887987484490946812305869429017217759602252397422326868142614275105609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1516887987484490946812305869429017217759602252397422326868142614275105609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442047824250688488941853638458732361864031629447763747721913161 : Int) * 1516887987484490946812305869429017217759602252397422326868142614275105609 = (442047824250688488941853638458732361864031629447763747721913161 : Int) * 1516887987484490946812305869429017217759602252397422326868142614275105609 := rfl
  have hBridge19 : (q11EdgeS002G005082F01LogP2 * (q11EdgeS002G005082F01LogY ^ 2)) = q11EdgeS002G005082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 2 q11EdgeS002G005082F01LogP2 q11EdgeS002G005082F01LogP3 q11EdgeS002G005082F01LogP2_exact hBridge19
theorem q11EdgeS002G005082F01LogP4_exact : (q11EdgeS002G005082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F01LogP4 := by
  have hBridge1 : q11EdgeS002G005082F01LogP4 = N3.frac (336738166666244564637663415138857947914486072832731903005944148965220987591041683681) (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321) := rfl
  have hBridge2 : q11EdgeS002G005082F01LogP3 = N3.frac (442047824250688488941853638458732361864031629447763747721913161) (1516887987484490946812305869429017217759602252397422326868142614275105609) := rfl
  have hBridge3 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt4 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge8 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge10 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge9.trans hBridge8
  have hInt11 : (1516887987484490946812305869429017217759602252397422326868142614275105609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442047824250688488941853638458732361864031629447763747721913161 : Int) * (761768632697257519321 : Int) * (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 : Int) = (336738166666244564637663415138857947914486072832731903005944148965220987591041683681 : Int) * 1516887987484490946812305869429017217759602252397422326868142614275105609 * 1148994202491043319703769 := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogP3 * (q11EdgeS002G005082F01LogY ^ 2)) = N3.frac (336738166666244564637663415138857947914486072832731903005944148965220987591041683681) (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336738166666244564637663415138857947914486072832731903005944148965220987591041683681 : Int) * 1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 = (336738166666244564637663415138857947914486072832731903005944148965220987591041683681 : Int) * 1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 := rfl
  have hBridge19 : (q11EdgeS002G005082F01LogP3 * (q11EdgeS002G005082F01LogY ^ 2)) = q11EdgeS002G005082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 3 q11EdgeS002G005082F01LogP3 q11EdgeS002G005082F01LogP4 q11EdgeS002G005082F01LogP3_exact hBridge19
theorem q11EdgeS002G005082F01LogP5_exact : (q11EdgeS002G005082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F01LogP5 := by
  have hBridge1 : q11EdgeS002G005082F01LogP5 = N3.frac (256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601) (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849) := rfl
  have hBridge2 : q11EdgeS002G005082F01LogP4 = N3.frac (336738166666244564637663415138857947914486072832731903005944148965220987591041683681) (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321) := rfl
  have hBridge3 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt4 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge8 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge10 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge9.trans hBridge8
  have hInt11 : (1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (336738166666244564637663415138857947914486072832731903005944148965220987591041683681 : Int) * (761768632697257519321 : Int) * (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 : Int) = (256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601 : Int) * 1742895503447986375801983463836649687078709356769789705779408166308735915915329514824653070340321 * 1148994202491043319703769 := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogP4 * (q11EdgeS002G005082F01LogY ^ 2)) = N3.frac (256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601) (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601 : Int) * 2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 = (256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601 : Int) * 2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 := rfl
  have hBridge19 : (q11EdgeS002G005082F01LogP4 * (q11EdgeS002G005082F01LogY ^ 2)) = q11EdgeS002G005082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 4 q11EdgeS002G005082F01LogP4 q11EdgeS002G005082F01LogP5 q11EdgeS002G005082F01LogP4_exact hBridge19
theorem q11EdgeS002G005082F01LogP6_exact : (q11EdgeS002G005082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F01LogP6 := by
  have hBridge1 : q11EdgeS002G005082F01LogP6 = N3.frac (195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921) (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881) := rfl
  have hBridge2 : q11EdgeS002G005082F01LogP5 = N3.frac (256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601) (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849) := rfl
  have hBridge3 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hInt4 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge8 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge10 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge9.trans hBridge8
  have hInt11 : (2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (256516572798326341331875573113132741070622398200701731159548740287020807719881273744947542397721227900601 : Int) * (761768632697257519321 : Int) * (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 : Int) = (195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921 : Int) * 2002576829009444548281343099454860336135802405115933791110114735442661508622487104093500519228499879820924950025736369849 * 1148994202491043319703769 := rfl
  have hBridge15 : (q11EdgeS002G005082F01LogP5 * (q11EdgeS002G005082F01LogY ^ 2)) = N3.frac (195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921) (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921 : Int) * 2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 = (195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921 : Int) * 2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 := rfl
  have hBridge19 : (q11EdgeS002G005082F01LogP5 * (q11EdgeS002G005082F01LogY ^ 2)) = q11EdgeS002G005082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01LogY ^ 2) 5 q11EdgeS002G005082F01LogP5 q11EdgeS002G005082F01LogP6 q11EdgeS002G005082F01LogP5_exact hBridge19
def q11EdgeS002G005082F01LogPositive : QI := ⟨((373982422591 : Rat) / 137438953472), ((1495929690365 : Rat) / 549755813888)⟩
theorem q11EdgeS002G005082F01LogPositive_exact : logPos q11EdgeS002G005082F01LogArgument q11EdgeS002G005082F01LogK = q11EdgeS002G005082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082F01LogArgument q11EdgeS002G005082F01LogK q11EdgeS002G005082F01LogDown q11EdgeS002G005082F01LogUp q11EdgeS002G005082F01LogY q11EdgeS002G005082F01LogH0 q11EdgeS002G005082F01LogP6 q11EdgeS002G005082F01LogPositive
    q11EdgeS002G005082F01LogDown_exact q11EdgeS002G005082F01LogUp_exact q11EdgeS002G005082F01LogY_exact q11EdgeS002G005082F01LogH0_exact q11EdgeS002G005082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F01LogDown = N3.frac (522155657499) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082F01LogUp = N3.frac (1044311314999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082F01LogY = N3.frac (-27600156389) (1071911471387) := rfl
  have hBridge7 : q11EdgeS002G005082F01LogH0 = N3.frac (6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132) (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785) := rfl
  have hBridge8 : q11EdgeS002G005082F01LogP6 = N3.frac (195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921) (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522155657499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522155657498 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1071911471387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071911471386 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27600156389 : Int) * 1 < (0 : Int) * 1071911471387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27600156388 rfl
  have hBridge16 : q11EdgeS002G005082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082F01LogY) = N3.frac (27600156389) (1071911471387) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27600156389) (1071911471387))
  have hInt18 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27600156389 : Int) * (6940462796819988293595505838736519517463145809716581359896507323881492296176221239240919168000258691949218451600893139429132 : Int) * (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 : Int) = (-191557858604268008784385208256690552847533640892087681299585894994013061877162412906112752684914904290255004510509078060321225382524348 : Int) * 1071911471387 * 6938928712517725359794853839611091064710555333726710586196547558308822127376917815683979299126752083579504951839176521526785 := rfl
  have hBridge22 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0) = N3.frac (-191557858604268008784385208256690552847533640892087681299585894994013061877162412906112752684914904290255004510509078060321225382524348) (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-191557858604268008784385208256690552847533640892087681299585894994013061877162412906112752684914904290255004510509078060321225382524348 : Int) * (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 : Int) = (-383115717208536017568770416513381105695067281784175362599171789988026123754324825812225505369829808580510009021018156120642450765048696 : Int) * 1 * 7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) = N3.frac (-383115717208536017568770416513381105695067281784175362599171789988026123754324825812225505369829808580510009021018156120642450765048696) (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2466413806729830734547365564162609930151233187961475269473536537227062870274414636992090717202904165772347245818652387598446036989655623234647559765427911947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27600156389 : Int) * (195406278924767578140033645302280582692876339991795006224362360575504331566627619027380349468117950764711631477107146025011921 : Int) * (2466413806729830734547365564162609930151233187961475269473536537227062870274414636992090717202904165772347245818652387598446036989655623234647559765427911947 : Int) = (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269 : Int) * 1071911471387 * 2300949166574749163294416911756018128573282309993690715439669205995381019254156468058482195368045983122904233152001084769267869122326948103260881 := rfl
  have hBridge32 : ((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) = N3.frac (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269) (2466413806729830734547365564162609930151233187961475269473536537227062870274414636992090717202904165772347245818652387598446036989655623234647559765427911947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1071911471387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27600156389 : Int) * (-27600156389 : Int) * (1148994202491043319703769 : Int) = (761768632697257519321 : Int) * 1071911471387 * 1071911471387 := rfl
  have hBridge37 : (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) = N3.frac (761768632697257519321) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082F01LogY ^ 2) = (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogY) := pow_two q11EdgeS002G005082F01LogY
  have hBridge39 : (q11EdgeS002G005082F01LogY ^ 2) = N3.frac (761768632697257519321) (1148994202491043319703769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1148994202491043319703769 - (761768632697257519321 : Int) * 1) * (1148994202491043319703769 : Int) = (1148232433858346062184448 : Int) * 1 * 1148994202491043319703769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2)) = N3.frac (1148232433858346062184448) (1148994202491043319703769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2466413806729830734547365564162609930151233187961475269473536537227062870274414636992090717202904165772347245818652387598446036989655623234647559765427911947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1148994202491043319703769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2464778605552013767190720494516554346351620029974377738714534475011741542693962030967669261204652595683078146057529109027694454372703361589119916969478324224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1148232433858346062184448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269 : Int) * 1148994202491043319703769 * (2464778605552013767190720494516554346351620029974377738714534475011741542693962030967669261204652595683078146057529109027694454372703361589119916969478324224 : Int) = (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269 : Int) * 2466413806729830734547365564162609930151233187961475269473536537227062870274414636992090717202904165772347245818652387598446036989655623234647559765427911947 * (1148232433858346062184448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))) = N3.frac (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269) (2464778605552013767190720494516554346351620029974377738714534475011741542693962030967669261204652595683078146057529109027694454372703361589119916969478324224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2464778605552013767190720494516554346351620029974377738714534475011741542693962030967669261204652595683078146057529109027694454372703361589119916969478324224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269 : Int) * (1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 : Int) = (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269 : Int) * 1 * 2464778605552013767190720494516554346351620029974377738714534475011741542693962030967669261204652595683078146057529109027694454372703361589119916969478324224 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2)))) = N3.frac (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269) (1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G005082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G005082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G005082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1044311314999 : Int) * 549755813888 - (522155657499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G005082F01LogUp - q11EdgeS002G005082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044311314998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522155657499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1044311314998 : Int) = (1 : Int) * 1099511627776 * (522155657499 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082F01LogUp - q11EdgeS002G005082F01LogDown) / q11EdgeS002G005082F01LogDown) = N3.frac (1) (1044311314998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-383115717208536017568770416513381105695067281784175362599171789988026123754324825812225505369829808580510009021018156120642450765048696 : Int) * 1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 - (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269 : Int) * 7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795) * (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) = (-10473949819517693978224110270917923006519149862980369421432418819432013839627158827564270466175892351361262457301473384592853514819012824282204716050209400809 : Int) * 7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 * 1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) = N3.frac (-10473949819517693978224110270917923006519149862980369421432418819432013839627158827564270466175892351361262457301473384592853514819012824282204716050209400809) (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10473949819517693978224110270917923006519149862980369421432418819432013839627158827564270466175892351361262457301473384592853514819012824282204716050209400809 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480) * (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 : Int) = (52768324161302894083505622842396388392054573632584262266082673259000228344514333552207378778411759580364905907699642575432393390552104881021238193801980486564774378059880039 : Int) * 203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) + ((q11EdgeS002G005082F01LogK : Rat) * L2.lo)) = N3.frac (52768324161302894083505622842396388392054573632584262266082673259000228344514333552207378778411759580364905907699642575432393390552104881021238193801980486564774378059880039) (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-383115717208536017568770416513381105695067281784175362599171789988026123754324825812225505369829808580510009021018156120642450765048696 : Int) * 1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 + (5393243857716139922141706352064699260681433740011477148621629573689127593785831658482409718305528410604243171255492303599788725189313269 : Int) * 7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795) * (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) = (-10473949819517693976444339797871596832212386766799018665407545685228226380582021068246858360226567904062067250260649009093453268304700364094274436737736022039 : Int) * 7437917286084376515736065751688131127018339799044879170593450585206331703899455510550788316330205830124075154722984276980200589081600795 * 1232389302776006883595360247258277173175810014987188869357267237505870771346981015483834630602326297841539073028764554513847227186351680794559958484739162112 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) = N3.frac (-10473949819517693976444339797871596832212386766799018665407545685228226380582021068246858360226567904062067250260649009093453268304700364094274436737736022039) (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044311314998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10473949819517693976444339797871596832212386766799018665407545685228226380582021068246858360226567904062067250260649009093453268304700364094274436737736022039 : Int) * 1044311314998 + (1 : Int) * 203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480) * (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) = (-10473949819322977868289914057488286619511701479290274184315809498872596817609048840709327741773096703966633273713105027916881185048915726107986222856729696279 : Int) * 203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 * 1044311314998 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) + ((q11EdgeS002G005082F01LogUp - q11EdgeS002G005082F01LogDown) / q11EdgeS002G005082F01LogDown)) = N3.frac (-10473949819322977868289914057488286619511701479290274184315809498872596817609048840709327741773096703966633273713105027916881185048915726107986222856729696279) (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10473949819322977868289914057488286619511701479290274184315809498872596817609048840709327741773096703966633273713105027916881185048915726107986222856729696279 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480) * (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 : Int) = (52768324161321463658886670391955199668507628646897059638081712330126304248959400611114774850178784871580226498652125153066383498848411653649388910882713958802781882771024281 : Int) * 203344234958041135793234440797615733574008652472886163443949094188468677272251867554832714049383839143853947049746151494784792485748027331102393149981961748480 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) + ((q11EdgeS002G005082F01LogUp - q11EdgeS002G005082F01LogDown) / q11EdgeS002G005082F01LogDown)) + ((q11EdgeS002G005082F01LogK : Rat) * L2.hi)) = N3.frac (52768324161321463658886670391955199668507628646897059638081712330126304248959400611114774850178784871580226498652125153066383498848411653649388910882713958802781882771024281) (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991859380728 : Int) * 19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 ≤ (52768324161302894083505622842396388392054573632584262266082673259000228344514333552207378778411759580364905907699642575432393390552104881021238193801980486564774378059880039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13142616608416428421477381778885895913424699039693446849306471140644903833651754354525283962500571588351137984468054325851335166660645958536987605619030882796722480180363264 rfl
  have hInt115 : (52768324161302894083505622842396388392054573632584262266082673259000228344514333552207378778411759580364905907699642575432393390552104881021238193801980486564774378059880039 : Int) * 1099511627776 < ((2991859380728 : Int)+1) * 19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6249800818459748011440636638245121158681533839266796704231764923166272206258740216667716263461479721601974336407700173086728691919755207530364036034217117203277519819636735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) + ((q11EdgeS002G005082F01LogK : Rat) * L2.lo))) = N3.frac (2991859380728) 1099511627776 := root129_rdn_cert (2991859380728 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991859380730 : Int)-1) * 19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 < (52768324161321463658886670391955199668507628646897059638081712330126304248959400611114774850178784871580226498652125153066383498848411653649388910882713958802781882771024281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14167663235864978664023980578237737276461282675451655497422994092560843706489194697442378322056096546252402866221054545668053009511361290568542832385920082650916689130029055 rfl
  have hInt119 : (52768324161321463658886670391955199668507628646897059638081712330126304248959400611114774850178784871580226498652125153066383498848411653649388910882713958802781882771024281 : Int) * 1099511627776 ≤ (2991859380730 : Int) * 19392417426876176432918018417131017072106232878960243553538236063811176039910494571193000225962051309953112320875754498938063858580401166067351641653248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5224754191011197768894037838893279795644950203508588056115241971250332333421299873750621903905954763700709454654699953270010849069039875498808809267327917349083310869970944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) + ((q11EdgeS002G005082F01LogUp - q11EdgeS002G005082F01LogDown) / q11EdgeS002G005082F01LogDown)) + ((q11EdgeS002G005082F01LogK : Rat) * L2.hi))) = N3.frac (2991859380730) 1099511627776 := root129_rup_cert (2991859380730 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082F01LogPositive.lo = N3.frac (373982422591) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G005082F01LogPositive.hi = N3.frac (1495929690365) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991859380728 : Int) * 137438953472 = (373982422591 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) + ((q11EdgeS002G005082F01LogK : Rat) * L2.lo))) = q11EdgeS002G005082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991859380730 : Int) * 549755813888 = (1495929690365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082F01LogY * q11EdgeS002G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082F01LogY) * q11EdgeS002G005082F01LogP6) / ((1 : Rat) - (q11EdgeS002G005082F01LogY ^ 2))))) + ((q11EdgeS002G005082F01LogUp - q11EdgeS002G005082F01LogDown) / q11EdgeS002G005082F01LogDown)) + ((q11EdgeS002G005082F01LogK : Rat) * L2.hi))) = q11EdgeS002G005082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082F01LogValue : QI := ⟨((373982422591 : Rat) / 137438953472), ((1495929690365 : Rat) / 549755813888)⟩
theorem q11EdgeS002G005082F01LogValue_exact : logI q11EdgeS002G005082F01LogArgument = q11EdgeS002G005082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082F01LogArgument q11EdgeS002G005082F01LogK q11EdgeS002G005082F01LogPositive q11EdgeS002G005082F01LogValue q11EdgeS002G005082F01LogK_exact q11EdgeS002G005082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F01LogArgument = N3.frac (613123721394952753249128315677284230670921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (613123721394952753249128315677284230670921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613123721394952753249128315677284230670920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F01LogPositive.lo = N3.frac (373982422591) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G005082F01LogPositive.hi = N3.frac (1495929690365) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G005082F01LogValue.lo = N3.frac (373982422591) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G005082F01LogValue.hi = N3.frac (1495929690365) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373982422591 : Int) * 137438953472 = (373982422591 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G005082F01LogPositive.lo = q11EdgeS002G005082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495929690365 : Int) * 549755813888 = (1495929690365 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G005082F01LogPositive.hi = q11EdgeS002G005082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082F01AtanMagnitude : Rat := ((782444281119291058589 : Rat) / 30077705010000000000)
def q11EdgeS002G005082F01AtanReduced : Rat := ((30077705010000000000 : Rat) / 782444281119291058589)
def q11EdgeS002G005082F01AtanRatio : Rat := ((30077705010000000000 : Rat) / 782444281119291058589)
def q11EdgeS002G005082F01AtanDown : Rat := ((42265995411 : Rat) / 1099511627776)
def q11EdgeS002G005082F01AtanUp : Rat := ((10566498853 : Rat) / 274877906944)
def q11EdgeS002G005082F01AtanIndex : Nat := 0
theorem q11EdgeS002G005082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082F01AtanArgument = q11EdgeS002G005082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082F01AtanArgument = N3.frac (782444281119291058589) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (782444281119291058589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782444281119291058589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082F01AtanMagnitude = N3.frac (782444281119291058589) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782444281119291058589 : Int) * 30077705010000000000 = (782444281119291058589 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082F01AtanArgument = q11EdgeS002G005082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082F01AtanMagnitude = q11EdgeS002G005082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G005082F01AtanMagnitude = N3.frac (782444281119291058589) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (782444281119291058589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752366576109291058588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (782444281119291058589 : Int) = (30077705010000000000 : Int) * 1 * (782444281119291058589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082F01AtanMagnitude) = N3.frac (30077705010000000000) (782444281119291058589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082F01AtanReduced = N3.frac (30077705010000000000) (782444281119291058589) := rfl
  have hInt14 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 782444281119291058589 = (30077705010000000000 : Int) * 782444281119291058589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082F01AtanMagnitude) = q11EdgeS002G005082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082F01AtanIndex_exact : atIdx q11EdgeS002G005082F01AtanReduced = q11EdgeS002G005082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G005082F01AtanReduced = N3.frac (30077705010000000000) (782444281119291058589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (782444281119291058589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782444281119291058588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30077705010000000000 : Int) * 8 < (1 : Int) * 782444281119291058589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541822641039291058588 rfl
  have hBridge13 : q11EdgeS002G005082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082F01AtanIndex]
theorem q11EdgeS002G005082F01AtanRatio_exact : (q11EdgeS002G005082F01AtanReduced - (q11EdgeS002G005082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082F01AtanReduced * ((q11EdgeS002G005082F01AtanIndex : Rat) / 4)) = q11EdgeS002G005082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G005082F01AtanReduced = N3.frac (30077705010000000000) (782444281119291058589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 1 - (0 : Int) * 782444281119291058589) * (782444281119291058589 : Int) = (30077705010000000000 : Int) * 782444281119291058589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082F01AtanReduced - ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (30077705010000000000) (782444281119291058589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 782444281119291058589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082F01AtanReduced * ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082F01AtanReduced * ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30077705010000000000 : Int) * 1 * (782444281119291058589 : Int) = (30077705010000000000 : Int) * 782444281119291058589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F01AtanReduced - ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F01AtanReduced * ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30077705010000000000) (782444281119291058589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082F01AtanRatio = N3.frac (30077705010000000000) (782444281119291058589) := rfl
  have hInt35 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (782444281119291058589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30077705010000000000 : Int) * 782444281119291058589 = (30077705010000000000 : Int) * 782444281119291058589 := rfl
  have hBridge38 : ((q11EdgeS002G005082F01AtanReduced - ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082F01AtanReduced * ((q11EdgeS002G005082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082F01AtanDown_exact : rdn q11EdgeS002G005082F01AtanRatio = q11EdgeS002G005082F01AtanDown := by
  have hBridge1 : q11EdgeS002G005082F01AtanRatio = N3.frac (30077705010000000000) (782444281119291058589) := rfl
  have hInt2 : 0 < (782444281119291058589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42265995411 : Int) * 782444281119291058589 ≤ (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160300531863993864921 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 < ((42265995411 : Int)+1) * 782444281119291058589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622143749255297193667 rfl
  have hBridge5 : (rdn q11EdgeS002G005082F01AtanRatio) = N3.frac (42265995411) 1099511627776 := root129_rdn_cert (42265995411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42265995411 : Int) * 1099511627776 = (42265995411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082F01AtanRatio) = q11EdgeS002G005082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082F01AtanUp_exact : rup q11EdgeS002G005082F01AtanRatio = q11EdgeS002G005082F01AtanUp := by
  have hBridge1 : q11EdgeS002G005082F01AtanRatio = N3.frac (30077705010000000000) (782444281119291058589) := rfl
  have hInt2 : 0 < (782444281119291058589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42265995412 : Int)-1) * 782444281119291058589 < (30077705010000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160300531863993864920 rfl
  have hInt4 : (30077705010000000000 : Int) * 1099511627776 ≤ (42265995412 : Int) * 782444281119291058589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622143749255297193668 rfl
  have hBridge5 : (rup q11EdgeS002G005082F01AtanRatio) = N3.frac (42265995412) 1099511627776 := root129_rup_cert (42265995412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082F01AtanUp = N3.frac (10566498853) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42265995412 : Int) * 274877906944 = (10566498853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082F01AtanRatio) = q11EdgeS002G005082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082F01AtanH0 : Rat := ((993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G005082F01AtanH1 : Rat := ((821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G005082F01AtanH2 : Rat := ((135903792211952263743611660773789373849690177991559157913881130317998137077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G005082F01AtanH3 : Rat := ((16058063408577755929756860178970318137542231106935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G005082F01AtanH4 : Rat := ((13282106286448176864237647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G005082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082F01AtanP1 : Rat := ((1786414368082673058921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G005082F01AtanP2 : Rat := ((3191276294492216104612804788527355137684241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G005082F01AtanP3 : Rat := ((5700941825002526686569051080796988289170739345692749323686163961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G005082F01AtanP4 : Rat := ((10184244387787969608594012634594266830240135716798405825410835675133780782060219746081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G005082F01AtanP5 : Rat := ((18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G005082F01AtanP6 : Rat := ((32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G005082F01AtanH6_exact : hsum (-q11EdgeS002G005082F01AtanDown ^ 2) 6 0 = q11EdgeS002G005082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge8 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (-1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082F01AtanH5_exact : hsum (-q11EdgeS002G005082F01AtanDown ^ 2) 5 1 = q11EdgeS002G005082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge8 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (-1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1786414368082673058921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH6)) = q11EdgeS002G005082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F01AtanDown ^ 2) 5 0 q11EdgeS002G005082F01AtanH6 q11EdgeS002G005082F01AtanH5 q11EdgeS002G005082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8febca731688b76 : q11EdgeS002G005082F01AtanH4 = N3.frac (13282106286448176864237647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanH4_exact : hsum (-q11EdgeS002G005082F01AtanDown ^ 2) 4 2 = q11EdgeS002G005082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge8 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (-1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F01AtanH4 = N3.frac (13282106286448176864237647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8febca731688b76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1786414368082673058921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1786414368082673058921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH5) = N3.frac (-1786414368082673058921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1786414368082673058921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282106286448176864237647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH5)) = N3.frac (13282106286448176864237647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282106286448176864237647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282106286448176864237647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH5)) = q11EdgeS002G005082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F01AtanDown ^ 2) 4 1 q11EdgeS002G005082F01AtanH5 q11EdgeS002G005082F01AtanH4 q11EdgeS002G005082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c67f1926a64424d2 : q11EdgeS002G005082F01AtanH3 = N3.frac (16058063408577755929756860178970318137542231106935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanH3_exact : hsum (-q11EdgeS002G005082F01AtanDown ^ 2) 3 3 = q11EdgeS002G005082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge8 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (-1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F01AtanH3 = N3.frac (16058063408577755929756860178970318137542231106935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c67f1926a64424d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F01AtanH4 = N3.frac (13282106286448176864237647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8febca731688b76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1786414368082673058921 : Int) * (13282106286448176864237647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2636371723168024354810425844113582667575266543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH4) = N3.frac (-2636371723168024354810425844113582667575266543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2636371723168024354810425844113582667575266543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16058063408577755929756860178970318137542231106935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH4)) = N3.frac (16058063408577755929756860178970318137542231106935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16058063408577755929756860178970318137542231106935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16058063408577755929756860178970318137542231106935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH4)) = q11EdgeS002G005082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F01AtanDown ^ 2) 3 2 q11EdgeS002G005082F01AtanH4 q11EdgeS002G005082F01AtanH3 q11EdgeS002G005082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c83ae44eb3ff325 : q11EdgeS002G005082F01AtanH2 = N3.frac (135903792211952263743611660773789373849690177991559157913881130317998137077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanH2_exact : hsum (-q11EdgeS002G005082F01AtanDown ^ 2) 2 4 = q11EdgeS002G005082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge8 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (-1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F01AtanH2 = N3.frac (135903792211952263743611660773789373849690177991559157913881130317998137077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c83ae44eb3ff325
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F01AtanH3 = N3.frac (16058063408577755929756860178970318137542231106935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c67f1926a64424d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1786414368082673058921 : Int) * (16058063408577755929756860178970318137542231106935 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-28686355196665926860449356683070373805216413572700372296509436306717135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH3) = N3.frac (-28686355196665926860449356683070373805216413572700372296509436306717135) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-28686355196665926860449356683070373805216413572700372296509436306717135 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135903792211952263743611660773789373849690177991559157913881130317998137077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH3)) = N3.frac (135903792211952263743611660773789373849690177991559157913881130317998137077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135903792211952263743611660773789373849690177991559157913881130317998137077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135903792211952263743611660773789373849690177991559157913881130317998137077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH3)) = q11EdgeS002G005082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F01AtanDown ^ 2) 2 3 q11EdgeS002G005082F01AtanH3 q11EdgeS002G005082F01AtanH2 q11EdgeS002G005082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f2d6f5b0ea54139 : q11EdgeS002G005082F01AtanH1 = N3.frac (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanH1_exact : hsum (-q11EdgeS002G005082F01AtanDown ^ 2) 1 5 = q11EdgeS002G005082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge8 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (-1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F01AtanH1 = N3.frac (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f2d6f5b0ea54139
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F01AtanH2 = N3.frac (135903792211952263743611660773789373849690177991559157913881130317998137077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c83ae44eb3ff325
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1786414368082673058921 : Int) * (135903792211952263743611660773789373849690177991559157913881130317998137077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-242780487084353607502839409439554274119304159669317795102029305547023719202156261789335055713917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH2) = N3.frac (-242780487084353607502839409439554274119304159669317795102029305547023719202156261789335055713917) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-242780487084353607502839409439554274119304159669317795102029305547023719202156261789335055713917 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH2)) = N3.frac (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH2)) = q11EdgeS002G005082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F01AtanDown ^ 2) 1 4 q11EdgeS002G005082F01AtanH2 q11EdgeS002G005082F01AtanH1 q11EdgeS002G005082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b919ae236cd2848 : q11EdgeS002G005082F01AtanH0 = N3.frac (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanH0_exact : hsum (-q11EdgeS002G005082F01AtanDown ^ 2) 0 6 = q11EdgeS002G005082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge8 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (-1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082F01AtanH0 = N3.frac (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b919ae236cd2848
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082F01AtanH1 = N3.frac (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f2d6f5b0ea54139
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1786414368082673058921 : Int) * (821626667368297320899574838646958901299683328628303363044304931094913523267940142973472398303440009 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-489255227928869823877770429756128685382185757758760334170465226507475921728417071974771818363677034542852262767015256763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH1) = N3.frac (-489255227928869823877770429756128685382185757758760334170465226507475921728417071974771818363677034542852262767015256763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-489255227928869823877770429756128685382185757758760334170465226507475921728417071974771818363677034542852262767015256763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH1)) = N3.frac (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082F01AtanDown ^ 2)) * q11EdgeS002G005082F01AtanH1)) = q11EdgeS002G005082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082F01AtanDown ^ 2) 0 5 q11EdgeS002G005082F01AtanH1 q11EdgeS002G005082F01AtanH0 q11EdgeS002G005082F01AtanH1_exact hBridge33
theorem q11EdgeS002G005082F01AtanP0_exact : (q11EdgeS002G005082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50406f899ff66cf6 : q11EdgeS002G005082F01AtanP1 = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanP1_exact : (q11EdgeS002G005082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G005082F01AtanP1 = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50406f899ff66cf6
  have hBridge2 : q11EdgeS002G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge10 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1786414368082673058921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01AtanP0 * (q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1786414368082673058921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1786414368082673058921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F01AtanP0 * (q11EdgeS002G005082F01AtanDown ^ 2)) = q11EdgeS002G005082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01AtanDown ^ 2) 0 q11EdgeS002G005082F01AtanP0 q11EdgeS002G005082F01AtanP1 q11EdgeS002G005082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21a973240164f240 : q11EdgeS002G005082F01AtanP2 = N3.frac (3191276294492216104612804788527355137684241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanP2_exact : (q11EdgeS002G005082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G005082F01AtanP2 = N3.frac (3191276294492216104612804788527355137684241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21a973240164f240
  have hBridge2 : q11EdgeS002G005082F01AtanP1 = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50406f899ff66cf6
  have hBridge3 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge10 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1786414368082673058921 : Int) * (1786414368082673058921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3191276294492216104612804788527355137684241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01AtanP1 * (q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (3191276294492216104612804788527355137684241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3191276294492216104612804788527355137684241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3191276294492216104612804788527355137684241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F01AtanP1 * (q11EdgeS002G005082F01AtanDown ^ 2)) = q11EdgeS002G005082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01AtanDown ^ 2) 1 q11EdgeS002G005082F01AtanP1 q11EdgeS002G005082F01AtanP2 q11EdgeS002G005082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_680d99c6f11efb89 : q11EdgeS002G005082F01AtanP3 = N3.frac (5700941825002526686569051080796988289170739345692749323686163961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanP3_exact : (q11EdgeS002G005082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G005082F01AtanP3 = N3.frac (5700941825002526686569051080796988289170739345692749323686163961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_680d99c6f11efb89
  have hBridge2 : q11EdgeS002G005082F01AtanP2 = N3.frac (3191276294492216104612804788527355137684241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21a973240164f240
  have hBridge3 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge10 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3191276294492216104612804788527355137684241 : Int) * (1786414368082673058921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5700941825002526686569051080796988289170739345692749323686163961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01AtanP2 * (q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (5700941825002526686569051080796988289170739345692749323686163961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5700941825002526686569051080796988289170739345692749323686163961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5700941825002526686569051080796988289170739345692749323686163961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F01AtanP2 * (q11EdgeS002G005082F01AtanDown ^ 2)) = q11EdgeS002G005082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01AtanDown ^ 2) 2 q11EdgeS002G005082F01AtanP2 q11EdgeS002G005082F01AtanP3 q11EdgeS002G005082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e56207c41b7ea154 : q11EdgeS002G005082F01AtanP4 = N3.frac (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanP4_exact : (q11EdgeS002G005082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G005082F01AtanP4 = N3.frac (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e56207c41b7ea154
  have hBridge2 : q11EdgeS002G005082F01AtanP3 = N3.frac (5700941825002526686569051080796988289170739345692749323686163961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_680d99c6f11efb89
  have hBridge3 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge10 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5700941825002526686569051080796988289170739345692749323686163961 : Int) * (1786414368082673058921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01AtanP3 * (q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F01AtanP3 * (q11EdgeS002G005082F01AtanDown ^ 2)) = q11EdgeS002G005082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01AtanDown ^ 2) 3 q11EdgeS002G005082F01AtanP3 q11EdgeS002G005082F01AtanP4 q11EdgeS002G005082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5fc91219d123672e : q11EdgeS002G005082F01AtanP5 = N3.frac (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanP5_exact : (q11EdgeS002G005082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G005082F01AtanP5 = N3.frac (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fc91219d123672e
  have hBridge2 : q11EdgeS002G005082F01AtanP4 = N3.frac (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e56207c41b7ea154
  have hBridge3 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge10 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10184244387787969608594012634594266830240135716798405825410835675133780782060219746081 : Int) * (1786414368082673058921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01AtanP4 * (q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F01AtanP4 * (q11EdgeS002G005082F01AtanDown ^ 2)) = q11EdgeS002G005082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01AtanDown ^ 2) 4 q11EdgeS002G005082F01AtanP4 q11EdgeS002G005082F01AtanP5 q11EdgeS002G005082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d464815516ce0d28 : q11EdgeS002G005082F01AtanP6 = N3.frac (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanP6_exact : (q11EdgeS002G005082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G005082F01AtanP6 = N3.frac (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d464815516ce0d28
  have hBridge2 : q11EdgeS002G005082F01AtanP5 = N3.frac (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fc91219d123672e
  have hBridge3 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42265995411 : Int) * (42265995411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786414368082673058921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082F01AtanDown ^ 2) = (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanDown) := pow_two q11EdgeS002G005082F01AtanDown
  have hBridge10 : (q11EdgeS002G005082F01AtanDown ^ 2) = N3.frac (1786414368082673058921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18193280502409755282677138833518982230474425599343889770702727527229025968036837068789172098645962171838601 : Int) * (1786414368082673058921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082F01AtanP5 * (q11EdgeS002G005082F01AtanDown ^ 2)) = N3.frac (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082F01AtanP5 * (q11EdgeS002G005082F01AtanDown ^ 2)) = q11EdgeS002G005082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082F01AtanDown ^ 2) 5 q11EdgeS002G005082F01AtanP5 q11EdgeS002G005082F01AtanP6 q11EdgeS002G005082F01AtanP5_exact hBridge19
def q11EdgeS002G005082F01AtanSeries : QI := ⟨((660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Rat) / (5005 * 2 ^ 520)), ((660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G005082F01AtanShifted : QI := ⟨((660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Rat) / (5005 * 2 ^ 520)), ((660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G005082F01AtanPositive : QI := ⟨((502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673 : Rat) / (95462799072265625 * 2 ^ 520)), ((502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G005082F01AtanValue : QI := ⟨((842431815485 : Rat) / 549755813888), ((421215907743 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ec162c6f695b5282 : q11EdgeS002G005082F01AtanSeries.lo = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a1936a623d6d252 : q11EdgeS002G005082F01AtanSeries.hi = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanSeries_exact : atser q11EdgeS002G005082F01AtanRatio = q11EdgeS002G005082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082F01AtanRatio q11EdgeS002G005082F01AtanDown q11EdgeS002G005082F01AtanUp q11EdgeS002G005082F01AtanH0 q11EdgeS002G005082F01AtanP6 q11EdgeS002G005082F01AtanSeries
    q11EdgeS002G005082F01AtanDown_exact q11EdgeS002G005082F01AtanUp_exact q11EdgeS002G005082F01AtanH0_exact q11EdgeS002G005082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F01AtanDown = N3.frac (42265995411) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082F01AtanUp = N3.frac (10566498853) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G005082F01AtanH0 = N3.frac (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b919ae236cd2848
  have hBridge7 : q11EdgeS002G005082F01AtanP6 = N3.frac (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d464815516ce0d28
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42265995411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42265995411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (42265995411 : Int) * (993676947835530937193651110791403442931554544481492292105633387041641858554755442860438689194489388068279868946740769692997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (41998745317233036974175387067044510497194684764150948592568572263950421659580804640166574350941143762582115095566626775250819080836767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanH0) = N3.frac (41998745317233036974175387067044510497194684764150948592568572263950421659580804640166574350941143762582115095566626775250819080836767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42265995411 : Int) * (32500737692063139611280344498299027966659413374926900248749766049385678988380128388676929893532344323995128658370317787375209521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1373676030146855389932627364399605813344587426704612388374112370330658707491993628799409943241606783778050005061034438339812279349749508131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanP6) = N3.frac (1373676030146855389932627364399605813344587426704612388374112370330658707491993628799409943241606783778050005061034438339812279349749508131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1373676030146855389932627364399605813344587426704612388374112370330658707491993628799409943241606783778050005061034438339812279349749508131 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1373676030146855389932627364399605813344587426704612388374112370330658707491993628799409943241606783778050005061034438339812279349749508131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanP6) / (13 : Rat)) = N3.frac (1373676030146855389932627364399605813344587426704612388374112370330658707491993628799409943241606783778050005061034438339812279349749508131) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((41998745317233036974175387067044510497194684764150948592568572263950421659580804640166574350941143762582115095566626775250819080836767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1373676030146855389932627364399605813344587426704612388374112370330658707491993628799409943241606783778050005061034438339812279349749508131 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanH0) - ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanP6) / (13 : Rat))) = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((41998745317233036974175387067044510497194684764150948592568572263950421659580804640166574350941143762582115095566626775250819080836767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1373676030146855389932627364399605813344587426704612388374112370330658707491993628799409943241606783778050005061034438339812279349749508131 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (660053778870486237270410274085419680865139561738742528469754988959503366336025289851519550307206530932401611343997568216536831614228849974590605238156316679331 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanH0) + ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanP6) / (13 : Rat))) = N3.frac (660053778870486237270410274085419680865139561738742528469754988959503366336025289851519550307206530932401611343997568216536831614228849974590605238156316679331) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10566498853 : Int) * 1099511627776 - (42265995411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G005082F01AtanUp - q11EdgeS002G005082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((660053778870486237270410274085419680865139561738742528469754988959503366336025289851519550307206530932401611343997568216536831614228849974590605238156316679331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanH0) + ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F01AtanUp - q11EdgeS002G005082F01AtanDown)) = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082F01AtanSeries.lo = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec162c6f695b5282
  have hBridge52 : q11EdgeS002G005082F01AtanSeries.hi = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a1936a623d6d252
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanH0) - ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanP6) / (13 : Rat))) = q11EdgeS002G005082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanH0) + ((q11EdgeS002G005082F01AtanDown * q11EdgeS002G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G005082F01AtanUp - q11EdgeS002G005082F01AtanDown)) = q11EdgeS002G005082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_84b8a207d85ca8e9 : q11EdgeS002G005082F01AtanShifted.lo = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4914cff70bad2c6 : q11EdgeS002G005082F01AtanShifted.hi = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanShifted_exact : atanS q11EdgeS002G005082F01AtanReduced = q11EdgeS002G005082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082F01AtanReduced q11EdgeS002G005082F01AtanRatio q11EdgeS002G005082F01AtanIndex q11EdgeS002G005082F01AtanSeries q11EdgeS002G005082F01AtanShifted
    q11EdgeS002G005082F01AtanIndex_exact q11EdgeS002G005082F01AtanRatio_exact q11EdgeS002G005082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F01AtanSeries.lo = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec162c6f695b5282
  have hBridge5 : q11EdgeS002G005082F01AtanSeries.hi = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a1936a623d6d252
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082F01AtanSeries.lo) = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082F01AtanSeries.hi) = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082F01AtanShifted.lo = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b8a207d85ca8e9
  have hBridge17 : q11EdgeS002G005082F01AtanShifted.hi = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4914cff70bad2c6
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082F01AtanSeries.lo) = q11EdgeS002G005082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082F01AtanSeries.hi) = q11EdgeS002G005082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_48bece4d760e6736 : q11EdgeS002G005082F01AtanPositive.lo = N3.frac (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd05a2d33dec76ff : q11EdgeS002G005082F01AtanPositive.hi = N3.frac (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082F01AtanPositive_exact : atanP q11EdgeS002G005082F01AtanMagnitude = q11EdgeS002G005082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082F01AtanMagnitude q11EdgeS002G005082F01AtanReduced q11EdgeS002G005082F01AtanShifted q11EdgeS002G005082F01AtanPositive
    q11EdgeS002G005082F01AtanReduced_exact q11EdgeS002G005082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F01AtanMagnitude = N3.frac (782444281119291058589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (782444281119291058589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752366576109291058588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082F01AtanShifted.lo = N3.frac (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b8a207d85ca8e9
  have hBridge24 : q11EdgeS002G005082F01AtanShifted.hi = N3.frac (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4914cff70bad2c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (660053778886110588764741815203484575000254359099014262173793169569553446918950275404312477235908662978234388659652502006799471761820567092865443106114299010211 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F01AtanShifted.hi) = N3.frac (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (660053778870486236212679730872341030617016491151046052194422670396951827287958764696912345538371436756855955047960344707438327717232332452935150138849195418461 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F01AtanShifted.lo) = N3.frac (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082F01AtanPositive.lo = N3.frac (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48bece4d760e6736
  have hBridge46 : q11EdgeS002G005082F01AtanPositive.hi = N3.frac (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd05a2d33dec76ff
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082F01AtanShifted.hi) = q11EdgeS002G005082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082F01AtanShifted.lo) = q11EdgeS002G005082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082F01AtanValue_exact : atanI q11EdgeS002G005082F01AtanArgument = q11EdgeS002G005082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082F01AtanArgument q11EdgeS002G005082F01AtanMagnitude q11EdgeS002G005082F01AtanPositive q11EdgeS002G005082F01AtanValue
    q11EdgeS002G005082F01AtanMagnitude_exact q11EdgeS002G005082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F01AtanArgument = N3.frac (782444281119291058589) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (782444281119291058589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782444281119291058589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082F01AtanPositive.lo = N3.frac (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48bece4d760e6736
  have hBridge10 : q11EdgeS002G005082F01AtanPositive.hi = N3.frac (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd05a2d33dec76ff
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1684863630970 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65415574407995426756664054895205670108249850714895319970699638931452075006954120309547451550986600568396946616649882009182572469982640776677535666526386168901416527748661248 rfl
  have hInt13 : (502107650571710681893138205597124140736749607067370329674770045563601771520812192963957052457661931414966216398956247001609399270889823305130436070987813198534837154665093673 : Int) * 1099511627776 < ((1684863630970 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262250825442408374431656233757237005028636018094015465456577827014970918013153802634267884690836405562406810464518881098840074910260487067960649945170151431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G005082F01AtanPositive.lo) = N3.frac (1684863630970) 1099511627776 := root129_rdn_cert (1684863630970 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1684863630972 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65415598391577751695703061824063225877005393143979271519707911002302699891081974564131749031069733209865399385007671072784746013063040229518732926765818047319828135344603135 rfl
  have hInt17 : (502107650572008692769564098714142416921631750120357888852368127311908899064567528480704703381959271761751989888249700359659069760026979579470489283003185629287683539266545111 : Int) * 1099511627776 ≤ (1684863630972 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 262250801458826049492617226828379449259880475664931513907569554944120293129025948379683587210753272920938357696161092035237901367180087615119452684930719552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G005082F01AtanPositive.hi) = N3.frac (1684863630972) 1099511627776 := root129_rup_cert (1684863630972 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082F01AtanValue.lo = N3.frac (842431815485) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G005082F01AtanValue.hi = N3.frac (421215907743) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684863630970 : Int) * 549755813888 = (842431815485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082F01AtanPositive.lo) = q11EdgeS002G005082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684863630972 : Int) * 274877906944 = (421215907743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082F01AtanPositive.hi) = q11EdgeS002G005082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082F01 : EV := ⟨⟨((1796511407757 : Rat) / 1099511627776), ((898255703881 : Rat) / 549755813888)⟩, ⟨((373982422591 : Rat) / 274877906944), ((1495929690365 : Rat) / 1099511627776)⟩, ⟨((842431815485 : Rat) / 549755813888), ((421215907743 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G005082F01AtU_exact : edge q11EdgeS002G005082F01U q11EdgeS002G005082Y = q11EdgeS002G005082F01 := by
  refine q11Edge082_exact q11EdgeS002G005082F01U q11EdgeS002G005082Y q11EdgeS002G005082F01LogArgument q11EdgeS002G005082F01AtanArgument q11EdgeS002G005082F01LogValue q11EdgeS002G005082F01AtanValue q11EdgeS002G005082F01
    q11EdgeS002G005082F01LogArgument_exact q11EdgeS002G005082F01AtanArgument_exact q11EdgeS002G005082F01LogValue_exact q11EdgeS002G005082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082F01U = N3.frac (782444281119291058589) (200862558245140805000) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (200862558245140805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200862558245140804999 rfl
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (782444281119291058589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782444281119291058589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082F01LogValue.lo = N3.frac (373982422591) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G005082F01LogValue.hi = N3.frac (1495929690365) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373982422591 : Int) * (274877906944 : Int) = (373982422591 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.lo) = N3.frac (373982422591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1495929690365 : Int) * (1099511627776 : Int) = (1495929690365 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.hi) = N3.frac (1495929690365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082F01AtanValue.lo = N3.frac (842431815485) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G005082F01AtanValue.hi = N3.frac (421215907743) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373982422591 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (99104515647 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.lo) - (1 : Rat)) = N3.frac (99104515647) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (782444281119291058589 : Int) * (99104515647 : Int) * (55212679593841594136967249920000 : Int) = (77543761501092447389480744242083 : Int) * 200862558245140805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.lo) - (1 : Rat))) = N3.frac (77543761501092447389480744242083) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13272278748519613975232512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (842431815485 : Int) * (13272278748519613975232512 : Int) = (3045482648701512028828125 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.lo) = N3.frac (3045482648701512028828125) (13272278748519613975232512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13272278748519613975232512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((77543761501092447389480744242083 : Int) * 13272278748519613975232512 + (3045482648701512028828125 : Int) * 55212679593841594136967249920000) * (55212679593841594136967249920000 : Int) = (90212969319690737429405744242083 : Int) * 55212679593841594136967249920000 * 13272278748519613975232512 := rfl
  have hBridge57 : ((q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.lo)) = N3.frac (90212969319690737429405744242083) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1495929690365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396418062589 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.hi) - (1 : Rat)) = N3.frac (396418062589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (782444281119291058589 : Int) * (396418062589 : Int) * (220850718375366376547868999680000 : Int) = (310175046005152233839042268026921 : Int) * 200862558245140805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.hi) - (1 : Rat))) = N3.frac (310175046005152233839042268026921) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (421215907743 : Int) * (86269811865377490839011328 : Int) = (19795637216583326394421875 : Int) * 40172511649028161 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.hi) = N3.frac (19795637216583326394421875) (86269811865377490839011328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((310175046005152233839042268026921 : Int) * 86269811865377490839011328 + (19795637216583326394421875 : Int) * 220850718375366376547868999680000) * (220850718375366376547868999680000 : Int) = (360851877279605549408762268026921 : Int) * 220850718375366376547868999680000 * 86269811865377490839011328 := rfl
  have hBridge77 : ((q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.hi)) = N3.frac (360851877279605549408762268026921) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55212679593841594136967249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1796511407757 : Int) * 55212679593841594136967249920000 ≤ (90212969319690737429405744242083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30960769251648111593373101457408 rfl
  have hInt80 : (90212969319690737429405744242083 : Int) * 1099511627776 < ((1796511407757 : Int)+1) * 55212679593841594136967249920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24251910342193482543594148462591 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.lo))) = N3.frac (1796511407757) 1099511627776 := root129_rdn_cert (1796511407757 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220850718375366376547868999680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1796511407762 : Int)-1) * 220850718375366376547868999680000 < (360851877279605549408762268026921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166888361473243695961849982877695 rfl
  have hInt84 : (360851877279605549408762268026921 : Int) * 1099511627776 ≤ (1796511407762 : Int) * 220850718375366376547868999680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53962356902122680586019016802304 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.hi))) = N3.frac (1796511407762) 1099511627776 := root129_rup_cert (1796511407762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082F01.g.lo = N3.frac (1796511407757) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1796511407757 : Int) * 1099511627776 = (1796511407757 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.lo))) = q11EdgeS002G005082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082F01.g.hi = N3.frac (898255703881) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1796511407762 : Int) * 549755813888 = (898255703881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082F01AtanValue.hi))) = q11EdgeS002G005082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082F01.l.lo = N3.frac (373982422591) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373982422591 : Int) * 274877906944 = (373982422591 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.lo) = q11EdgeS002G005082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082F01.l.hi = N3.frac (1495929690365) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1495929690365 : Int) * 1099511627776 = (1495929690365 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082F01LogValue.hi) = q11EdgeS002G005082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082F01.a.lo = N3.frac (842431815485) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842431815485 : Int) * 549755813888 = (842431815485 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G005082F01AtanValue.lo = q11EdgeS002G005082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082F01.a.hi = N3.frac (421215907743) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (421215907743 : Int) * 274877906944 = (421215907743 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G005082F01AtanValue.hi = q11EdgeS002G005082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082F01_exact : edge (q11EdgeS002G005082X + frequencyEdge 1) q11EdgeS002G005082Y = q11EdgeS002G005082F01 := by
  rw [q11EdgeS002G005082F01U_exact]
  exact q11EdgeS002G005082F01AtU_exact

end Li2Lean.P0.Q11Data
end
