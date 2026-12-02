/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G035.Coordinates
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
def q11EdgeS003G035082P04U : Rat := ((8061495604255659918899 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082P04LogArgument : Rat := ((71410434670717563273314432034123443257372201 : Rat) / 27509505230580133188872563402957830025000000)
def q11EdgeS003G035082P04AtanArgument : Rat := ((8061495604255659918899 : Rat) / 2534309233950000000000)
theorem q11EdgeS003G035082P04U_exact : q11EdgeS003G035082X - pinnedEdge 4 = q11EdgeS003G035082P04U := by
  have hBridge1 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11995208442300822172649 : Int) * 32 - (24 : Int) * 5244950450726883005000) * (5244950450726883005000 : Int) = (8061495604255659918899 : Int) * 5244950450726883005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G035082X - pinnedEdge 4) = N3.frac (8061495604255659918899) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082P04U = N3.frac (8061495604255659918899) (5244950450726883005000) := rfl
  have hInt9 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8061495604255659918899 : Int) * 5244950450726883005000 = (8061495604255659918899 : Int) * 5244950450726883005000 := rfl
  have hBridge12 : (q11EdgeS003G035082X - pinnedEdge 4) = q11EdgeS003G035082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G035082P04LogArgument_exact : q11EdgeS003G035082P04U ^ 2 + q11EdgeS003G035082Y ^ 2 = q11EdgeS003G035082P04LogArgument := by
  have hBridge1 : q11EdgeS003G035082P04U = N3.frac (8061495604255659918899) (5244950450726883005000) := rfl
  have hInt2 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8061495604255659918899 : Int) * (8061495604255659918899 : Int) * (27509505230580133188872563402957830025000000 : Int) = (64987711377433327440711932034123443257372201 : Int) * 5244950450726883005000 * 5244950450726883005000 := rfl
  have hBridge6 : (q11EdgeS003G035082P04U * q11EdgeS003G035082P04U) = N3.frac (64987711377433327440711932034123443257372201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04U ^ 2) = (q11EdgeS003G035082P04U * q11EdgeS003G035082P04U) := pow_two q11EdgeS003G035082P04U
  have hBridge8 : (q11EdgeS003G035082P04U ^ 2) = N3.frac (64987711377433327440711932034123443257372201) (27509505230580133188872563402957830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506861846790000000 : Int) * (506861846790000000 : Int) * (1100380209223205327554902536118313201 : Int) = (256908931731369433304100000000000000 : Int) * 1048990090145376601 * 1048990090145376601 := rfl
  have hBridge14 : (q11EdgeS003G035082Y * q11EdgeS003G035082Y) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G035082Y ^ 2) = (q11EdgeS003G035082Y * q11EdgeS003G035082Y) := pow_two q11EdgeS003G035082Y
  have hBridge16 : (q11EdgeS003G035082Y ^ 2) = N3.frac (256908931731369433304100000000000000) (1100380209223205327554902536118313201) := hBridge15.trans hBridge14
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100380209223205327554902536118313201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((64987711377433327440711932034123443257372201 : Int) * 1100380209223205327554902536118313201 + (256908931731369433304100000000000000 : Int) * 27509505230580133188872563402957830025000000) * (27509505230580133188872563402957830025000000 : Int) = (71410434670717563273314432034123443257372201 : Int) * 27509505230580133188872563402957830025000000 * 1100380209223205327554902536118313201 := rfl
  have hBridge21 : ((q11EdgeS003G035082P04U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = N3.frac (71410434670717563273314432034123443257372201) (27509505230580133188872563402957830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G035082P04LogArgument = N3.frac (71410434670717563273314432034123443257372201) (27509505230580133188872563402957830025000000) := rfl
  have hInt23 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71410434670717563273314432034123443257372201 : Int) * 27509505230580133188872563402957830025000000 = (71410434670717563273314432034123443257372201 : Int) * 27509505230580133188872563402957830025000000 := rfl
  have hBridge26 : ((q11EdgeS003G035082P04U ^ 2) + (q11EdgeS003G035082Y ^ 2)) = q11EdgeS003G035082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G035082P04AtanArgument_exact : q11EdgeS003G035082P04U / q11EdgeS003G035082Y = q11EdgeS003G035082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G035082P04U = N3.frac (8061495604255659918899) (5244950450726883005000) := rfl
  have hBridge2 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
  have hInt3 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (506861846790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8061495604255659918899 : Int) * 1048990090145376601 * (2534309233950000000000 : Int) = (8061495604255659918899 : Int) * 5244950450726883005000 * (506861846790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G035082P04U / q11EdgeS003G035082Y) = N3.frac (8061495604255659918899) (2534309233950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G035082P04AtanArgument = N3.frac (8061495604255659918899) (2534309233950000000000) := rfl
  have hInt10 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8061495604255659918899 : Int) * 2534309233950000000000 = (8061495604255659918899 : Int) * 2534309233950000000000 := rfl
  have hBridge13 : (q11EdgeS003G035082P04U / q11EdgeS003G035082Y) = q11EdgeS003G035082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G035082P04LogK : Int := 1
def q11EdgeS003G035082P04LogDown : Rat := ((713540670823 : Rat) / 549755813888)
def q11EdgeS003G035082P04LogUp : Rat := ((1427081341647 : Rat) / 1099511627776)
def q11EdgeS003G035082P04LogY : Rat := ((163784856935 : Rat) / 1263296484711)
theorem q11EdgeS003G035082P04LogK_exact : logRed q11EdgeS003G035082P04LogArgument = q11EdgeS003G035082P04LogK := by
  have hBridge1 : q11EdgeS003G035082P04LogArgument = N3.frac (71410434670717563273314432034123443257372201) (27509505230580133188872563402957830025000000) := rfl
  have hInt2 : (27509505230580133188872563402957830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3900521421801957998213654318610256972532199 : Int) * 71410434670717563273314432034123443257372201 + (10125152300583530681573930967548205843017824 : Int) * 27509505230580133188872563402957830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G035082P04LogArgument.num = (71410434670717563273314432034123443257372201 : Int) ∧ q11EdgeS003G035082P04LogArgument.den = (27509505230580133188872563402957830025000000 : Nat) := N3.canonical hInt2 (-3900521421801957998213654318610256972532199) (10125152300583530681573930967548205843017824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 71410434670717563273314432034123443257372201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (71410434670717563273314432034123443257372201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 71410434670717563273314432034123443257372201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27509505230580133188872563402957830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27509505230580133188872563402957830025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27509505230580133188872563402957830025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55019010461160266377745126805915660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71410434670717563273314432034123443257372201 : Int) * 1 * (55019010461160266377745126805915660050000000 : Int) = (71410434670717563273314432034123443257372201 : Int) * 27509505230580133188872563402957830025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G035082P04LogArgument / pow2z (1 : Int)) = N3.frac (71410434670717563273314432034123443257372201) (55019010461160266377745126805915660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (55019010461160266377745126805915660050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55019010461160266377745126805915660049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (71410434670717563273314432034123443257372201 : Int) * 3 ≤ (4 : Int) * 55019010461160266377745126805915660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5844737832488375691037211121292310427883397 rfl
  have hBridge42 : (q11EdgeS003G035082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (55019010461160266377745126805915660050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55019010461160266377745126805915660049999999 rfl
  have hInt45 : (2 : Int) * 55019010461160266377745126805915660050000000 ≤ (71410434670717563273314432034123443257372201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104193283089832157064453042490539009672116603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G035082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G035082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G035082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 71410434670717563273314432034123443257372201 : Int) - (Nat.log2 27509505230580133188872563402957830025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G035082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G035082P04LogDown_exact : rdn (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK) = q11EdgeS003G035082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogArgument = N3.frac (71410434670717563273314432034123443257372201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55019010461160266377745126805915660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71410434670717563273314432034123443257372201 : Int) * 1 * (55019010461160266377745126805915660050000000 : Int) = (71410434670717563273314432034123443257372201 : Int) * 27509505230580133188872563402957830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK) = N3.frac (71410434670717563273314432034123443257372201) (55019010461160266377745126805915660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55019010461160266377745126805915660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1427081341646 : Int) * 55019010461160266377745126805915660050000000 ≤ (71410434670717563273314432034123443257372201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44472440414965750087467079559636991501854976 rfl
  have hInt18 : (71410434670717563273314432034123443257372201 : Int) * 1099511627776 < ((1427081341646 : Int)+1) * 55019010461160266377745126805915660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10546570046194516290278047246278668548145023 rfl
  have hBridge19 : (rdn (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK)) = N3.frac (1427081341646) 1099511627776 := root129_rdn_cert (1427081341646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P04LogDown = N3.frac (713540670823) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427081341646 : Int) * 549755813888 = (713540670823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK)) = q11EdgeS003G035082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P04LogUp_exact : rup (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK) = q11EdgeS003G035082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G035082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G035082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogArgument = N3.frac (71410434670717563273314432034123443257372201) (27509505230580133188872563402957830025000000) := rfl
  have hInt10 : (27509505230580133188872563402957830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55019010461160266377745126805915660050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71410434670717563273314432034123443257372201 : Int) * 1 * (55019010461160266377745126805915660050000000 : Int) = (71410434670717563273314432034123443257372201 : Int) * 27509505230580133188872563402957830025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK) = N3.frac (71410434670717563273314432034123443257372201) (55019010461160266377745126805915660050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55019010461160266377745126805915660050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1427081341647 : Int)-1) * 55019010461160266377745126805915660050000000 < (71410434670717563273314432034123443257372201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44472440414965750087467079559636991501854975 rfl
  have hInt18 : (71410434670717563273314432034123443257372201 : Int) * 1099511627776 ≤ (1427081341647 : Int) * 55019010461160266377745126805915660050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10546570046194516290278047246278668548145024 rfl
  have hBridge19 : (rup (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK)) = N3.frac (1427081341647) 1099511627776 := root129_rup_cert (1427081341647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G035082P04LogUp = N3.frac (1427081341647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427081341647 : Int) * 1099511627776 = (1427081341647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G035082P04LogArgument / pow2z q11EdgeS003G035082P04LogK)) = q11EdgeS003G035082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G035082P04LogY_exact : logCoordinate q11EdgeS003G035082P04LogDown = q11EdgeS003G035082P04LogY := by
  have hBridge1 : q11EdgeS003G035082P04LogDown = N3.frac (713540670823) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((713540670823 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (163784856935 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G035082P04LogDown - (1 : Rat)) = N3.frac (163784856935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((713540670823 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1263296484711 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G035082P04LogDown + (1 : Rat)) = N3.frac (1263296484711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163784856935 : Int) * 549755813888 * (1263296484711 : Int) = (163784856935 : Int) * 549755813888 * (1263296484711 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G035082P04LogDown - (1 : Rat)) / (q11EdgeS003G035082P04LogDown + (1 : Rat))) = N3.frac (163784856935) (1263296484711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G035082P04LogDown = ((q11EdgeS003G035082P04LogDown - (1 : Rat)) / (q11EdgeS003G035082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G035082P04LogDown = N3.frac (163784856935) (1263296484711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt23 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163784856935 : Int) * 1263296484711 = (163784856935 : Int) * 1263296484711 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G035082P04LogDown = q11EdgeS003G035082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G035082P04LogH0 : Rat := ((114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436 : Rat) / 113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611)
def q11EdgeS003G035082P04LogH1 : Rat := ((24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217 : Rat) / 71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291)
def q11EdgeS003G035082P04LogH2 : Rat := ((45255972789365248636037204701133629764721312087115295000727639663630414496 : Rat) / 223560161899168890788745476235665949817951703052341319185189406248490186855)
def q11EdgeS003G035082P04LogH3 : Rat := ((28387808586376383924578663103855737511696543576151 : Rat) / 196115480265514025486395843439733211407418434102957)
def q11EdgeS003G035082P04LogH4 : Rat := ((1977391933929537131404084 : Rat) / 17555098091114868424288731)
def q11EdgeS003G035082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P04LogP1 : Rat := ((26825479361218417594225 : Rat) / 1595918008283169856753521)
def q11EdgeS003G035082P04LogP2 : Rat := ((719606342959155281652971726825917036753350625 : Rat) / 2546954289162519811511634330386145602693745897441)
def q11EdgeS003G035082P04LogP3 : Rat := ((19303785101252682360194123986342011875220546333081058373220400140625 : Rat) / 4064730216348525287068099567921199087599121873678933076094352840881639761)
def q11EdgeS003G035082P04LogP4 : Rat := ((517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625 : Rat) / 6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481)
def q11EdgeS003G035082P04LogP5 : Rat := ((13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625 : Rat) / 10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601)
def q11EdgeS003G035082P04LogP6 : Rat := ((372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625 : Rat) / 16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121)
theorem q11EdgeS003G035082P04LogH6_exact : hsum (q11EdgeS003G035082P04LogY ^ 2) 6 0 = q11EdgeS003G035082P04LogH6 := by
  have hBridge1 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt2 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge6 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge8 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G035082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G035082P04LogH5_exact : hsum (q11EdgeS003G035082P04LogY ^ 2) 5 1 = q11EdgeS003G035082P04LogH5 := by
  have hBridge1 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt2 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge6 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge8 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26825479361218417594225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1595918008283169856753521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH6)) = q11EdgeS003G035082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 5 0 q11EdgeS003G035082P04LogH6 q11EdgeS003G035082P04LogH5 q11EdgeS003G035082P04LogH6_exact hBridge32
theorem q11EdgeS003G035082P04LogH4_exact : hsum (q11EdgeS003G035082P04LogY ^ 2) 4 2 = q11EdgeS003G035082P04LogH4 := by
  have hBridge1 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt2 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge6 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge8 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogH4 = N3.frac (1977391933929537131404084) (17555098091114868424288731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17555098091114868424288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26825479361218417594225 : Int) * (1 : Int) * (17555098091114868424288731 : Int) = (26825479361218417594225 : Int) * 1595918008283169856753521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH5) = N3.frac (26825479361218417594225) (17555098091114868424288731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17555098091114868424288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17555098091114868424288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17555098091114868424288731 + (26825479361218417594225 : Int) * 9) * (17555098091114868424288731 : Int) = (1977391933929537131404084 : Int) * 9 * 17555098091114868424288731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH5)) = N3.frac (1977391933929537131404084) (17555098091114868424288731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17555098091114868424288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17555098091114868424288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1977391933929537131404084 : Int) * 17555098091114868424288731 = (1977391933929537131404084 : Int) * 17555098091114868424288731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH5)) = q11EdgeS003G035082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 4 1 q11EdgeS003G035082P04LogH5 q11EdgeS003G035082P04LogH4 q11EdgeS003G035082P04LogH5_exact hBridge32
theorem q11EdgeS003G035082P04LogH3_exact : hsum (q11EdgeS003G035082P04LogY ^ 2) 3 3 = q11EdgeS003G035082P04LogH3 := by
  have hBridge1 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt2 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge6 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge8 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogH3 = N3.frac (28387808586376383924578663103855737511696543576151) (196115480265514025486395843439733211407418434102957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P04LogH4 = N3.frac (1977391933929537131404084) (17555098091114868424288731) := rfl
  have hInt19 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17555098091114868424288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28016497180787717926627977634247601629631204871851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26825479361218417594225 : Int) * (1977391933929537131404084 : Int) * (28016497180787717926627977634247601629631204871851 : Int) = (53044486512666571135812209944019411723619814900 : Int) * 1595918008283169856753521 * 17555098091114868424288731 := rfl
  have hBridge23 : ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH4) = N3.frac (53044486512666571135812209944019411723619814900) (28016497180787717926627977634247601629631204871851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28016497180787717926627977634247601629631204871851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (196115480265514025486395843439733211407418434102957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28016497180787717926627977634247601629631204871851 + (53044486512666571135812209944019411723619814900 : Int) * 7) * (196115480265514025486395843439733211407418434102957 : Int) = (28387808586376383924578663103855737511696543576151 : Int) * 7 * 28016497180787717926627977634247601629631204871851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH4)) = N3.frac (28387808586376383924578663103855737511696543576151) (196115480265514025486395843439733211407418434102957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196115480265514025486395843439733211407418434102957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196115480265514025486395843439733211407418434102957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28387808586376383924578663103855737511696543576151 : Int) * 196115480265514025486395843439733211407418434102957 = (28387808586376383924578663103855737511696543576151 : Int) * 196115480265514025486395843439733211407418434102957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH4)) = q11EdgeS003G035082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 3 2 q11EdgeS003G035082P04LogH4 q11EdgeS003G035082P04LogH3 q11EdgeS003G035082P04LogH4_exact hBridge32
theorem q11EdgeS003G035082P04LogH2_exact : hsum (q11EdgeS003G035082P04LogY ^ 2) 2 4 = q11EdgeS003G035082P04LogH2 := by
  have hBridge1 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt2 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge6 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge8 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogH2 = N3.frac (45255972789365248636037204701133629764721312087115295000727639663630414496) (223560161899168890788745476235665949817951703052341319185189406248490186855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P04LogH3 = N3.frac (28387808586376383924578663103855737511696543576151) (196115480265514025486395843439733211407418434102957) := rfl
  have hInt19 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196115480265514025486395843439733211407418434102957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44712032379833778157749095247133189963590340610468263837037881249698037371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26825479361218417594225 : Int) * (28387808586376383924578663103855737511696543576151 : Int) * (44712032379833778157749095247133189963590340610468263837037881249698037371 : Int) = (108788081906294095657621890800087960226194295329406232737951682786475425 : Int) * 1595918008283169856753521 * 196115480265514025486395843439733211407418434102957 := rfl
  have hBridge23 : ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH3) = N3.frac (108788081906294095657621890800087960226194295329406232737951682786475425) (44712032379833778157749095247133189963590340610468263837037881249698037371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44712032379833778157749095247133189963590340610468263837037881249698037371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (223560161899168890788745476235665949817951703052341319185189406248490186855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44712032379833778157749095247133189963590340610468263837037881249698037371 + (108788081906294095657621890800087960226194295329406232737951682786475425 : Int) * 5) * (223560161899168890788745476235665949817951703052341319185189406248490186855 : Int) = (45255972789365248636037204701133629764721312087115295000727639663630414496 : Int) * 5 * 44712032379833778157749095247133189963590340610468263837037881249698037371 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH3)) = N3.frac (45255972789365248636037204701133629764721312087115295000727639663630414496) (223560161899168890788745476235665949817951703052341319185189406248490186855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (223560161899168890788745476235665949817951703052341319185189406248490186855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (223560161899168890788745476235665949817951703052341319185189406248490186855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45255972789365248636037204701133629764721312087115295000727639663630414496 : Int) * 223560161899168890788745476235665949817951703052341319185189406248490186855 = (45255972789365248636037204701133629764721312087115295000727639663630414496 : Int) * 223560161899168890788745476235665949817951703052341319185189406248490186855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH3)) = q11EdgeS003G035082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 2 3 q11EdgeS003G035082P04LogH3 q11EdgeS003G035082P04LogH2 q11EdgeS003G035082P04LogH3_exact hBridge32
theorem q11EdgeS003G035082P04LogH1_exact : hsum (q11EdgeS003G035082P04LogY ^ 2) 1 5 = q11EdgeS003G035082P04LogH1 := by
  have hBridge1 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt2 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge6 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge8 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogH1 = N3.frac (24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217) (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P04LogH2 = N3.frac (45255972789365248636037204701133629764721312087115295000727639663630414496) (223560161899168890788745476235665949817951703052341319185189406248490186855) := rfl
  have hInt19 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (223560161899168890788745476235665949817951703052341319185189406248490186855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26825479361218417594225 : Int) * (45255972789365248636037204701133629764721312087115295000727639663630414496 : Int) * (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) = (242802632806595955655522931162058913488992462170640692366619782826644553414823212083951177177120 : Int) * 1595918008283169856753521 * 223560161899168890788745476235665949817951703052341319185189406248490186855 := rfl
  have hBridge23 : ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH2) = N3.frac (242802632806595955655522931162058913488992462170640692366619782826644553414823212083951177177120) (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 + (242802632806595955655522931162058913488992462170640692366619782826644553414823212083951177177120 : Int) * 3) * (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) = (24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217 : Int) * 3 * 71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH2)) = N3.frac (24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217) (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217 : Int) * 71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 = (24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217 : Int) * 71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH2)) = q11EdgeS003G035082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 1 4 q11EdgeS003G035082P04LogH2 q11EdgeS003G035082P04LogH1 q11EdgeS003G035082P04LogH2_exact hBridge32
theorem q11EdgeS003G035082P04LogH0_exact : hsum (q11EdgeS003G035082P04LogY ^ 2) 0 6 = q11EdgeS003G035082P04LogH0 := by
  have hBridge1 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt2 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge6 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge8 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G035082P04LogH0 = N3.frac (114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436) (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G035082P04LogH1 = N3.frac (24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217) (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291) := rfl
  have hInt19 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26825479361218417594225 : Int) * (24028381853445570093250579419947909971437304038712502691778532941161085665883687069078085641788217 : Int) * (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) = (644572861493079288630921491577855411100869817466742410384517440900342434758024107107468214769481031121037234484092246825 : Int) * 1595918008283169856753521 * 71356737661916922412785169466357553173844934729625585998235739475003323337406591570982403393833291 := rfl
  have hBridge23 : ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH1) = N3.frac (644572861493079288630921491577855411100869817466742410384517440900342434758024107107468214769481031121037234484092246825) (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 + (644572861493079288630921491577855411100869817466742410384517440900342434758024107107468214769481031121037234484092246825 : Int) * 1) * (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) = (114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436 : Int) * 1 * 113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH1)) = N3.frac (114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436) (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436 : Int) * 113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 = (114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436 : Int) * 113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G035082P04LogY ^ 2) * q11EdgeS003G035082P04LogH1)) = q11EdgeS003G035082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 0 5 q11EdgeS003G035082P04LogH1 q11EdgeS003G035082P04LogH0 q11EdgeS003G035082P04LogH1_exact hBridge32
theorem q11EdgeS003G035082P04LogP0_exact : (q11EdgeS003G035082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P04LogP0 := by
  have hBridge1 : q11EdgeS003G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G035082P04LogP1_exact : (q11EdgeS003G035082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P04LogP1 := by
  have hBridge1 : q11EdgeS003G035082P04LogP1 = N3.frac (26825479361218417594225) (1595918008283169856753521) := rfl
  have hBridge2 : q11EdgeS003G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt4 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge8 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge10 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26825479361218417594225 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1 * 1595918008283169856753521 := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogP0 * (q11EdgeS003G035082P04LogY ^ 2)) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26825479361218417594225 : Int) * 1595918008283169856753521 = (26825479361218417594225 : Int) * 1595918008283169856753521 := rfl
  have hBridge19 : (q11EdgeS003G035082P04LogP0 * (q11EdgeS003G035082P04LogY ^ 2)) = q11EdgeS003G035082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 0 q11EdgeS003G035082P04LogP0 q11EdgeS003G035082P04LogP1 q11EdgeS003G035082P04LogP0_exact hBridge19
theorem q11EdgeS003G035082P04LogP2_exact : (q11EdgeS003G035082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P04LogP2 := by
  have hBridge1 : q11EdgeS003G035082P04LogP2 = N3.frac (719606342959155281652971726825917036753350625) (2546954289162519811511634330386145602693745897441) := rfl
  have hBridge2 : q11EdgeS003G035082P04LogP1 = N3.frac (26825479361218417594225) (1595918008283169856753521) := rfl
  have hBridge3 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt4 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge8 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge10 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge9.trans hBridge8
  have hInt11 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2546954289162519811511634330386145602693745897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26825479361218417594225 : Int) * (26825479361218417594225 : Int) * (2546954289162519811511634330386145602693745897441 : Int) = (719606342959155281652971726825917036753350625 : Int) * 1595918008283169856753521 * 1595918008283169856753521 := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogP1 * (q11EdgeS003G035082P04LogY ^ 2)) = N3.frac (719606342959155281652971726825917036753350625) (2546954289162519811511634330386145602693745897441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2546954289162519811511634330386145602693745897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2546954289162519811511634330386145602693745897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (719606342959155281652971726825917036753350625 : Int) * 2546954289162519811511634330386145602693745897441 = (719606342959155281652971726825917036753350625 : Int) * 2546954289162519811511634330386145602693745897441 := rfl
  have hBridge19 : (q11EdgeS003G035082P04LogP1 * (q11EdgeS003G035082P04LogY ^ 2)) = q11EdgeS003G035082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 1 q11EdgeS003G035082P04LogP1 q11EdgeS003G035082P04LogP2 q11EdgeS003G035082P04LogP1_exact hBridge19
theorem q11EdgeS003G035082P04LogP3_exact : (q11EdgeS003G035082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P04LogP3 := by
  have hBridge1 : q11EdgeS003G035082P04LogP3 = N3.frac (19303785101252682360194123986342011875220546333081058373220400140625) (4064730216348525287068099567921199087599121873678933076094352840881639761) := rfl
  have hBridge2 : q11EdgeS003G035082P04LogP2 = N3.frac (719606342959155281652971726825917036753350625) (2546954289162519811511634330386145602693745897441) := rfl
  have hBridge3 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt4 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge8 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge10 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge9.trans hBridge8
  have hInt11 : (2546954289162519811511634330386145602693745897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4064730216348525287068099567921199087599121873678933076094352840881639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (719606342959155281652971726825917036753350625 : Int) * (26825479361218417594225 : Int) * (4064730216348525287068099567921199087599121873678933076094352840881639761 : Int) = (19303785101252682360194123986342011875220546333081058373220400140625 : Int) * 2546954289162519811511634330386145602693745897441 * 1595918008283169856753521 := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogP2 * (q11EdgeS003G035082P04LogY ^ 2)) = N3.frac (19303785101252682360194123986342011875220546333081058373220400140625) (4064730216348525287068099567921199087599121873678933076094352840881639761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4064730216348525287068099567921199087599121873678933076094352840881639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4064730216348525287068099567921199087599121873678933076094352840881639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19303785101252682360194123986342011875220546333081058373220400140625 : Int) * 4064730216348525287068099567921199087599121873678933076094352840881639761 = (19303785101252682360194123986342011875220546333081058373220400140625 : Int) * 4064730216348525287068099567921199087599121873678933076094352840881639761 := rfl
  have hBridge19 : (q11EdgeS003G035082P04LogP2 * (q11EdgeS003G035082P04LogY ^ 2)) = q11EdgeS003G035082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 2 q11EdgeS003G035082P04LogP2 q11EdgeS003G035082P04LogP3 q11EdgeS003G035082P04LogP2_exact hBridge19
theorem q11EdgeS003G035082P04LogP4_exact : (q11EdgeS003G035082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P04LogP4 := by
  have hBridge1 : q11EdgeS003G035082P04LogP4 = N3.frac (517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625) (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481) := rfl
  have hBridge2 : q11EdgeS003G035082P04LogP3 = N3.frac (19303785101252682360194123986342011875220546333081058373220400140625) (4064730216348525287068099567921199087599121873678933076094352840881639761) := rfl
  have hBridge3 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt4 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge8 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge10 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge9.trans hBridge8
  have hInt11 : (4064730216348525287068099567921199087599121873678933076094352840881639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19303785101252682360194123986342011875220546333081058373220400140625 : Int) * (26825479361218417594225 : Int) * (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 : Int) = (517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625 : Int) * 4064730216348525287068099567921199087599121873678933076094352840881639761 * 1595918008283169856753521 := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogP3 * (q11EdgeS003G035082P04LogY ^ 2)) = N3.frac (517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625) (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625 : Int) * 6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 = (517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625 : Int) * 6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 := rfl
  have hBridge19 : (q11EdgeS003G035082P04LogP3 * (q11EdgeS003G035082P04LogY ^ 2)) = q11EdgeS003G035082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 3 q11EdgeS003G035082P04LogP3 q11EdgeS003G035082P04LogP4 q11EdgeS003G035082P04LogP3_exact hBridge19
theorem q11EdgeS003G035082P04LogP5_exact : (q11EdgeS003G035082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P04LogP5 := by
  have hBridge1 : q11EdgeS003G035082P04LogP5 = N3.frac (13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625) (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601) := rfl
  have hBridge2 : q11EdgeS003G035082P04LogP4 = N3.frac (517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625) (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481) := rfl
  have hBridge3 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt4 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge8 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge10 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge9.trans hBridge8
  have hInt11 : (6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517833288827049412200528249864034380911023861973042215552221789378293027105032164187890625 : Int) * (26825479361218417594225 : Int) * (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 : Int) = (13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625 : Int) * 6486976151083356582980469951487050288531357702693235090748703588636665757946053779180218490348481 * 1595918008283169856753521 := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogP4 * (q11EdgeS003G035082P04LogY ^ 2)) = N3.frac (13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625) (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625 : Int) * 10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 = (13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625 : Int) * 10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 := rfl
  have hBridge19 : (q11EdgeS003G035082P04LogP4 * (q11EdgeS003G035082P04LogY ^ 2)) = q11EdgeS003G035082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 4 q11EdgeS003G035082P04LogP4 q11EdgeS003G035082P04LogP5 q11EdgeS003G035082P04LogP4_exact hBridge19
theorem q11EdgeS003G035082P04LogP6_exact : (q11EdgeS003G035082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P04LogP6 := by
  have hBridge1 : q11EdgeS003G035082P04LogP6 = N3.frac (372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625) (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121) := rfl
  have hBridge2 : q11EdgeS003G035082P04LogP5 = N3.frac (13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625) (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601) := rfl
  have hBridge3 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hInt4 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge8 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge10 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge9.trans hBridge8
  have hInt11 : (10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13891126201981869806667675864743145084932535059567629787391559171187168783105885321080797128756054896189931640625 : Int) * (26825479361218417594225 : Int) * (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 : Int) = (372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625 : Int) * 10352682058817373587329659391820783597007731344800300613723941640072045578380058074540970089133701681048022171654613751601 * 1595918008283169856753521 := rfl
  have hBridge15 : (q11EdgeS003G035082P04LogP5 * (q11EdgeS003G035082P04LogY ^ 2)) = N3.frac (372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625) (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625 : Int) * 16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 = (372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625 : Int) * 16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 := rfl
  have hBridge19 : (q11EdgeS003G035082P04LogP5 * (q11EdgeS003G035082P04LogY ^ 2)) = q11EdgeS003G035082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04LogY ^ 2) 5 q11EdgeS003G035082P04LogP5 q11EdgeS003G035082P04LogP6 q11EdgeS003G035082P04LogP5_exact hBridge19
def q11EdgeS003G035082P04LogPositive : QI := ⟨((524418894881 : Rat) / 549755813888), ((1048837789777 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P04LogPositive_exact : logPos q11EdgeS003G035082P04LogArgument q11EdgeS003G035082P04LogK = q11EdgeS003G035082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G035082P04LogArgument q11EdgeS003G035082P04LogK q11EdgeS003G035082P04LogDown q11EdgeS003G035082P04LogUp q11EdgeS003G035082P04LogY q11EdgeS003G035082P04LogH0 q11EdgeS003G035082P04LogP6 q11EdgeS003G035082P04LogPositive
    q11EdgeS003G035082P04LogDown_exact q11EdgeS003G035082P04LogUp_exact q11EdgeS003G035082P04LogY_exact q11EdgeS003G035082P04LogH0_exact q11EdgeS003G035082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P04LogDown = N3.frac (713540670823) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G035082P04LogUp = N3.frac (1427081341647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082P04LogY = N3.frac (163784856935) (1263296484711) := rfl
  have hBridge7 : q11EdgeS003G035082P04LogH0 = N3.frac (114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436) (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611) := rfl
  have hBridge8 : q11EdgeS003G035082P04LogP6 = N3.frac (372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625) (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (713540670823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713540670822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G035082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1263296484711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263296484710 rfl
  have hInt15 : (0 : Int) * 1263296484711 ≤ (163784856935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163784856935 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G035082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163784856935 : Int) * (114524075508484188749257174801606474978185914610270049161347875481692843796938662927058139195240199522649281122684843514436 : Int) * (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 : Int) = (18757309322770220233006622962403403512471837270275206283606778517535256632894901098478405668519732111777967800859533278104762867213660 : Int) * 1263296484711 * 113879502646991109460626253310028619567085044792803306750963358040792501362180638819950670980470718491528243888200751267611 := rfl
  have hBridge21 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0) = N3.frac (18757309322770220233006622962403403512471837270275206283606778517535256632894901098478405668519732111777967800859533278104762867213660) (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18757309322770220233006622962403403512471837270275206283606778517535256632894901098478405668519732111777967800859533278104762867213660 : Int) * (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 : Int) = (37514618645540440466013245924806807024943674540550412567213557035070513265789802196956811337039464223555935601719066556209525734427320 : Int) * 1 * 143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) = N3.frac (37514618645540440466013245924806807024943674540550412567213557035070513265789802196956811337039464223555935601719066556209525734427320) (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20872224606936073897338513843035671251980059306897415043869780251483796875831828785763612865673278680497211738401447830810051338286159918924188984014416057031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163784856935 : Int) * (372636119235345032161065540525744585668535605564851456049502317339139174651472848501080789886142819607234193838914643628237519775390625 : Int) * (20872224606936073897338513843035671251980059306897415043869780251483796875831828785763612865673278680497211738401447830810051338286159918924188984014416057031 : Int) = (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375 : Int) * 1263296484711 * 16522031731696729186893026602577585688544824511948886905850140608342219452658993353869786113543763139110894688830307634301705703391831148176137121 := rfl
  have hBridge31 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) = N3.frac (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375) (20872224606936073897338513843035671251980059306897415043869780251483796875831828785763612865673278680497211738401447830810051338286159918924188984014416057031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1263296484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (163784856935 : Int) * (163784856935 : Int) * (1595918008283169856753521 : Int) = (26825479361218417594225 : Int) * 1263296484711 * 1263296484711 := rfl
  have hBridge36 : (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) = N3.frac (26825479361218417594225) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G035082P04LogY ^ 2) = (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogY) := pow_two q11EdgeS003G035082P04LogY
  have hBridge38 : (q11EdgeS003G035082P04LogY ^ 2) = N3.frac (26825479361218417594225) (1595918008283169856753521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1595918008283169856753521 - (26825479361218417594225 : Int) * 1) * (1595918008283169856753521 : Int) = (1569092528921951439159296 : Int) * 1 * 1595918008283169856753521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2)) = N3.frac (1569092528921951439159296) (1595918008283169856753521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (20872224606936073897338513843035671251980059306897415043869780251483796875831828785763612865673278680497211738401447830810051338286159918924188984014416057031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1595918008283169856753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20521387391295900279617443652113735159726409431365657090534337517938854309054421002409978552452486777513221183910248529684299068191363613157264573803115053056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1569092528921951439159296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375 : Int) * 1595918008283169856753521 * (20521387391295900279617443652113735159726409431365657090534337517938854309054421002409978552452486777513221183910248529684299068191363613157264573803115053056 : Int) = (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375 : Int) * 20872224606936073897338513843035671251980059306897415043869780251483796875831828785763612865673278680497211738401447830810051338286159918924188984014416057031 * (1569092528921951439159296 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))) = N3.frac (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375) (20521387391295900279617443652113735159726409431365657090534337517938854309054421002409978552452486777513221183910248529684299068191363613157264573803115053056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (20521387391295900279617443652113735159726409431365657090534337517938854309054421002409978552452486777513221183910248529684299068191363613157264573803115053056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375 : Int) * (10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 : Int) = (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375 : Int) * 1 * 20521387391295900279617443652113735159726409431365657090534337517938854309054421002409978552452486777513221183910248529684299068191363613157264573803115053056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2)))) = N3.frac (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375) (10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G035082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G035082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G035082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1427081341647 : Int) * 549755813888 - (713540670823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G035082P04LogUp - q11EdgeS003G035082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1427081341646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (713540670823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1427081341646 : Int) = (1 : Int) * 1099511627776 * (713540670823 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G035082P04LogUp - q11EdgeS003G035082P04LogDown) / q11EdgeS003G035082P04LogDown) = N3.frac (1) (1427081341646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (37622543550709150512631980028875181126165083957503704665979618782887899566599771837751627346162892425440905503835455637754548291684166624121651718639044263936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37514618645540440466013245924806807024943674540550412567213557035070513265789802196956811337039464223555935601719066556209525734427320 : Int) * 10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 - (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375 : Int) * 143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421) * (37622543550709150512631980028875181126165083957503704665979618782887899566599771837751627346162892425440905503835455637754548291684166624121651718639044263936 : Int) = (9810651306788489155051224985433762561463318570444009519040165523161607677743469874674234499719659516348348179314059711533003696938000770084709535936463201745 : Int) * 143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 * 10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) = N3.frac (9810651306788489155051224985433762561463318570444009519040165523161607677743469874674234499719659516348348179314059711533003696938000770084709535936463201745) (37622543550709150512631980028875181126165083957503704665979618782887899566599771837751627346162892425440905503835455637754548291684166624121651718639044263936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G035082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (37622543550709150512631980028875181126165083957503704665979618782887899566599771837751627346162892425440905503835455637754548291684166624121651718639044263936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (17939826751093459373775472654759970248301069239379741986265000716632795127200971526027501748162695133896305801313140696408533235399325668392968997306368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9810651306788489155051224985433762561463318570444009519040165523161607677743469874674234499719659516348348179314059711533003696938000770084709535936463201745 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 37622543550709150512631980028875181126165083957503704665979618782887899566599771837751627346162892425440905503835455637754548291684166624121651718639044263936) * (17939826751093459373775472654759970248301069239379741986265000716632795127200971526027501748162695133896305801313140696408533235399325668392968997306368000000000000000000000 : Int) = (17113023421505112944905295102040219857869982061487850522529113296561780830028149500036297786433596571745172239680899813581215317168400729432540822046686543765002997868920581 : Int) * 37622543550709150512631980028875181126165083957503704665979618782887899566599771837751627346162892425440905503835455637754548291684166624121651718639044263936 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) + ((q11EdgeS003G035082P04LogK : Rat) * L2.lo)) = N3.frac (17113023421505112944905295102040219857869982061487850522529113296561780830028149500036297786433596571745172239680899813581215317168400729432540822046686543765002997868920581) (17939826751093459373775472654759970248301069239379741986265000716632795127200971526027501748162695133896305801313140696408533235399325668392968997306368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37514618645540440466013245924806807024943674540550412567213557035070513265789802196956811337039464223555935601719066556209525734427320 : Int) * 10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 + (61032153477774587687863093432167521648071955488392785593594177323341879596345458978786446364378696648348365328946693342327391502611586849365234375 : Int) * 143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421) * (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 : Int) = (29431953921708174841664715885434275739897641187589611577865137852543894934343930975142303596692280369061375864205843171835838344345204923311583518495424761485 : Int) * 143863575374580888142878961071157783141902487727928392769748624925701243111411480062628025904054418402416095138135079567042253530995421 * 10260693695647950139808721826056867579863204715682828545267168758969427154527210501204989276226243388756610591955124264842149534095681806578632286901557526528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) = N3.frac (29431953921708174841664715885434275739897641187589611577865137852543894934343930975142303596692280369061375864205843171835838344345204923311583518495424761485) (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1427081341646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29431953921708174841664715885434275739897641187589611577865137852543894934343930975142303596692280369061375864205843171835838344345204923311583518495424761485 : Int) * 1427081341646 + (1 : Int) * 112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808) * (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 : Int) = (29431953921787264678633606236062154051972787402943253985802737058019211824225128705578150968374577124654458047993705916924134634799067876062401548002080968333 : Int) * 112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 * 1427081341646 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) + ((q11EdgeS003G035082P04LogUp - q11EdgeS003G035082P04LogDown) / q11EdgeS003G035082P04LogDown)) = N3.frac (29431953921787264678633606236062154051972787402943253985802737058019211824225128705578150968374577124654458047993705916924134634799067876062401548002080968333) (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G035082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53819480253280378121326417964279910744903207718139225958795002149898385381602914578082505244488085401688917403939422089225599706197977005178906991919104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((29431953921787264678633606236062154051972787402943253985802737058019211824225128705578150968374577124654458047993705916924134634799067876062401548002080968333 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808) * (53819480253280378121326417964279910744903207718139225958795002149898385381602914578082505244488085401688917403939422089225599706197977005178906991919104000000000000000000000 : Int) = (51339070265193304577586597066838525431268679376763323340000944502229831351641769065286863848762401411060458541137624109819347789281658989102493350590849971227624729211962097 : Int) * 112867630652127451537895940086625543378495251872511113997938856348663698699799315513254882038488677276322716511506366913263644875052499872364955155917132791808 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) + ((q11EdgeS003G035082P04LogUp - q11EdgeS003G035082P04LogDown) / q11EdgeS003G035082P04LogDown)) + ((q11EdgeS003G035082P04LogK : Rat) * L2.hi)) = N3.frac (51339070265193304577586597066838525431268679376763323340000944502229831351641769065286863848762401411060458541137624109819347789281658989102493350590849971227624729211962097) (53819480253280378121326417964279910744903207718139225958795002149898385381602914578082505244488085401688917403939422089225599706197977005178906991919104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (17939826751093459373775472654759970248301069239379741986265000716632795127200971526027501748162695133896305801313140696408533235399325668392968997306368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1048837789762 : Int) * 17939826751093459373775472654759970248301069239379741986265000716632795127200971526027501748162695133896305801313140696408533235399325668392968997306368000000000000000000000 ≤ (17113023421505112944905295102040219857869982061487850522529113296561780830028149500036297786433596571745172239680899813581215317168400729432540822046686543765002997868920581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17834451674342659340564470686571544022051571801342407802082152395972415748209160676717067716793474374900967579397555343624813626523766436321124914489493808376727095377657856 rfl
  have hInt114 : (17113023421505112944905295102040219857869982061487850522529113296561780830028149500036297786433596571745172239680899813581215317168400729432540822046686543765002997868920581 : Int) * 1099511627776 < ((1048837789762 : Int)+1) * 17939826751093459373775472654759970248301069239379741986265000716632795127200971526027501748162695133896305801313140696408533235399325668392968997306368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105375076750800033211001968188426226249497438037334184182848320660379378991810849310434031369220758995338221915585352783719608875559232071844082816874191623272904622342143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) + ((q11EdgeS003G035082P04LogK : Rat) * L2.lo))) = N3.frac (1048837789762) 1099511627776 := root129_rdn_cert (1048837789762 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (53819480253280378121326417964279910744903207718139225958795002149898385381602914578082505244488085401688917403939422089225599706197977005178906991919104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1048837789777 : Int)-1) * 53819480253280378121326417964279910744903207718139225958795002149898385381602914578082505244488085401688917403939422089225599706197977005178906991919104000000000000000000000 < (51339070265193304577586597066838525431268679376763323340000944502229831351641769065286863848762401411060458541137624109819347789281658989102493350590849971227624729211962097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45461848997244039465731263998963930205112697789857079849569164478130496850057313941024259268468793453148084366563813804942750455508594348455971285607727033915663003284406271 rfl
  have hInt118 : (51339070265193304577586597066838525431268679376763323340000944502229831351641769065286863848762401411060458541137624109819347789281658989102493350590849971227624729211962097 : Int) * 1099511627776 ≤ (1048837789777 : Int) * 53819480253280378121326417964279910744903207718139225958795002149898385381602914578082505244488085401688917403939422089225599706197977005178906991919104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8357631256036338655595153965315980539790509928282146109225837671767888531545600637058245976019291948540833037375608284282849250689382656722935706311376966084336996715593728 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) + ((q11EdgeS003G035082P04LogUp - q11EdgeS003G035082P04LogDown) / q11EdgeS003G035082P04LogDown)) + ((q11EdgeS003G035082P04LogK : Rat) * L2.hi))) = N3.frac (1048837789777) 1099511627776 := root129_rup_cert (1048837789777 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G035082P04LogPositive.lo = N3.frac (524418894881) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G035082P04LogPositive.hi = N3.frac (1048837789777) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1048837789762 : Int) * 549755813888 = (524418894881 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) + ((q11EdgeS003G035082P04LogK : Rat) * L2.lo))) = q11EdgeS003G035082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1048837789777 : Int) * 1099511627776 = (1048837789777 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G035082P04LogY * q11EdgeS003G035082P04LogP6) / ((1 : Rat) - (q11EdgeS003G035082P04LogY ^ 2))))) + ((q11EdgeS003G035082P04LogUp - q11EdgeS003G035082P04LogDown) / q11EdgeS003G035082P04LogDown)) + ((q11EdgeS003G035082P04LogK : Rat) * L2.hi))) = q11EdgeS003G035082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G035082P04LogValue : QI := ⟨((524418894881 : Rat) / 549755813888), ((1048837789777 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G035082P04LogValue_exact : logI q11EdgeS003G035082P04LogArgument = q11EdgeS003G035082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G035082P04LogArgument q11EdgeS003G035082P04LogK q11EdgeS003G035082P04LogPositive q11EdgeS003G035082P04LogValue q11EdgeS003G035082P04LogK_exact q11EdgeS003G035082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P04LogArgument = N3.frac (71410434670717563273314432034123443257372201) (27509505230580133188872563402957830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27509505230580133188872563402957830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509505230580133188872563402957830024999999 rfl
  have hInt7 : (0 : Int) * 27509505230580133188872563402957830025000000 < (71410434670717563273314432034123443257372201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71410434670717563273314432034123443257372200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G035082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P04LogPositive.lo = N3.frac (524418894881) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G035082P04LogPositive.hi = N3.frac (1048837789777) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G035082P04LogValue.lo = N3.frac (524418894881) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G035082P04LogValue.hi = N3.frac (1048837789777) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (524418894881 : Int) * 549755813888 = (524418894881 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G035082P04LogPositive.lo = q11EdgeS003G035082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1048837789777 : Int) * 1099511627776 = (1048837789777 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G035082P04LogPositive.hi = q11EdgeS003G035082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G035082P04AtanMagnitude : Rat := ((8061495604255659918899 : Rat) / 2534309233950000000000)
def q11EdgeS003G035082P04AtanReduced : Rat := ((2534309233950000000000 : Rat) / 8061495604255659918899)
def q11EdgeS003G035082P04AtanRatio : Rat := ((2075741331544340081101 : Rat) / 34780291650972639675596)
def q11EdgeS003G035082P04AtanDown : Rat := ((16405136515 : Rat) / 274877906944)
def q11EdgeS003G035082P04AtanUp : Rat := ((65620546061 : Rat) / 1099511627776)
def q11EdgeS003G035082P04AtanIndex : Nat := 1
theorem q11EdgeS003G035082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G035082P04AtanArgument = q11EdgeS003G035082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G035082P04AtanArgument = N3.frac (8061495604255659918899) (2534309233950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (0 : Int) * 2534309233950000000000 ≤ (8061495604255659918899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8061495604255659918899 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G035082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G035082P04AtanMagnitude = N3.frac (8061495604255659918899) (2534309233950000000000) := rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8061495604255659918899 : Int) * 2534309233950000000000 = (8061495604255659918899 : Int) * 2534309233950000000000 := rfl
  have hBridge11 : q11EdgeS003G035082P04AtanArgument = q11EdgeS003G035082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G035082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G035082P04AtanMagnitude = q11EdgeS003G035082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G035082P04AtanMagnitude = N3.frac (8061495604255659918899) (2534309233950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt5 : (1 : Int) * 2534309233950000000000 < (8061495604255659918899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527186370305659918898 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2534309233950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2534309233950000000000 * (8061495604255659918899 : Int) = (2534309233950000000000 : Int) * 1 * (8061495604255659918899 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G035082P04AtanMagnitude) = N3.frac (2534309233950000000000) (8061495604255659918899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G035082P04AtanReduced = N3.frac (2534309233950000000000) (8061495604255659918899) := rfl
  have hInt14 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2534309233950000000000 : Int) * 8061495604255659918899 = (2534309233950000000000 : Int) * 8061495604255659918899 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G035082P04AtanMagnitude) = q11EdgeS003G035082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G035082P04AtanIndex_exact : atIdx q11EdgeS003G035082P04AtanReduced = q11EdgeS003G035082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G035082P04AtanReduced = N3.frac (2534309233950000000000) (8061495604255659918899) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8061495604255659918899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8061495604255659918898 rfl
  have hInt12 : (1 : Int) * 8061495604255659918899 ≤ (2534309233950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12212978267344340081101 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G035082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8061495604255659918899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8061495604255659918898 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2534309233950000000000 : Int) * 8 < (3 : Int) * 8061495604255659918899 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3910012941166979756696 rfl
  have hBridge25 : q11EdgeS003G035082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G035082P04AtanIndex]
theorem q11EdgeS003G035082P04AtanRatio_exact : (q11EdgeS003G035082P04AtanReduced - (q11EdgeS003G035082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G035082P04AtanReduced * ((q11EdgeS003G035082P04AtanIndex : Rat) / 4)) = q11EdgeS003G035082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G035082P04AtanReduced = N3.frac (2534309233950000000000) (8061495604255659918899) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G035082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G035082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G035082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32245982417022639675596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2534309233950000000000 : Int) * 4 - (1 : Int) * 8061495604255659918899) * (32245982417022639675596 : Int) = (2075741331544340081101 : Int) * 8061495604255659918899 * 4 := rfl
  have hBridge16 : (q11EdgeS003G035082P04AtanReduced - ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2075741331544340081101) (32245982417022639675596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2534309233950000000000 : Int) * (1 : Int) * (8061495604255659918899 : Int) = (633577308487500000000 : Int) * 8061495604255659918899 * 4 := rfl
  have hBridge22 : (q11EdgeS003G035082P04AtanReduced * ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (633577308487500000000) (8061495604255659918899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8061495604255659918899 + (633577308487500000000 : Int) * 1) * (8061495604255659918899 : Int) = (8695072912743159918899 : Int) * 1 * 8061495604255659918899 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G035082P04AtanReduced * ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8695072912743159918899) (8061495604255659918899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32245982417022639675596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8061495604255659918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34780291650972639675596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8695072912743159918899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2075741331544340081101 : Int) * 8061495604255659918899 * (34780291650972639675596 : Int) = (2075741331544340081101 : Int) * 32245982417022639675596 * (8695072912743159918899 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P04AtanReduced - ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P04AtanReduced * ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2075741331544340081101) (34780291650972639675596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G035082P04AtanRatio = N3.frac (2075741331544340081101) (34780291650972639675596) := rfl
  have hInt35 : (34780291650972639675596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34780291650972639675596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2075741331544340081101 : Int) * 34780291650972639675596 = (2075741331544340081101 : Int) * 34780291650972639675596 := rfl
  have hBridge38 : ((q11EdgeS003G035082P04AtanReduced - ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G035082P04AtanReduced * ((q11EdgeS003G035082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G035082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G035082P04AtanDown_exact : rdn q11EdgeS003G035082P04AtanRatio = q11EdgeS003G035082P04AtanDown := by
  have hBridge1 : q11EdgeS003G035082P04AtanRatio = N3.frac (2075741331544340081101) (34780291650972639675596) := rfl
  have hInt2 : 0 < (34780291650972639675596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65620546060 : Int) * 34780291650972639675596 ≤ (2075741331544340081101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25355512858849588309616 rfl
  have hInt4 : (2075741331544340081101 : Int) * 1099511627776 < ((65620546060 : Int)+1) * 34780291650972639675596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9424778792123051365979 rfl
  have hBridge5 : (rdn q11EdgeS003G035082P04AtanRatio) = N3.frac (65620546060) 1099511627776 := root129_rdn_cert (65620546060 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65620546060 : Int) * 274877906944 = (16405136515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G035082P04AtanRatio) = q11EdgeS003G035082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G035082P04AtanUp_exact : rup q11EdgeS003G035082P04AtanRatio = q11EdgeS003G035082P04AtanUp := by
  have hBridge1 : q11EdgeS003G035082P04AtanRatio = N3.frac (2075741331544340081101) (34780291650972639675596) := rfl
  have hInt2 : 0 < (34780291650972639675596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65620546061 : Int)-1) * 34780291650972639675596 < (2075741331544340081101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25355512858849588309615 rfl
  have hInt4 : (2075741331544340081101 : Int) * 1099511627776 ≤ (65620546061 : Int) * 34780291650972639675596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9424778792123051365980 rfl
  have hBridge5 : (rup q11EdgeS003G035082P04AtanRatio) = N3.frac (65620546061) 1099511627776 := root129_rup_cert (65620546061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G035082P04AtanUp = N3.frac (65620546061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65620546061 : Int) * 1099511627776 = (65620546061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G035082P04AtanRatio) = q11EdgeS003G035082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G035082P04AtanH0 : Rat := ((1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS003G035082P04AtanH1 : Rat := ((7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711 : Rat) / (693 * 2 ^ 304))
def q11EdgeS003G035082P04AtanH2 : Rat := ((298173445669827949075171378583227118307835665645643377450214498506843133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G035082P04AtanH3 : Rat := ((563628871748767352291185062658247356837450231279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G035082P04AtanH4 : Rat := ((828714344448375480503471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G035082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G035082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G035082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G035082P04AtanP1 : Rat := ((269128504075786345225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G035082P04AtanP2 : Rat := ((72430151706070547433807156922562880300625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G035082P04AtanP3 : Rat := ((19493018378637030631216944403085838851847375553233518033265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G035082P04AtanP4 : Rat := ((5246126876164394233102247715039971804184656757502731903637380653585331690375390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G035082P04AtanP5 : Rat := ((1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G035082P04AtanP6 : Rat := ((379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G035082P04AtanH6_exact : hsum (-q11EdgeS003G035082P04AtanDown ^ 2) 6 0 = q11EdgeS003G035082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge8 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (-269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G035082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G035082P04AtanH5_exact : hsum (-q11EdgeS003G035082P04AtanDown ^ 2) 5 1 = q11EdgeS003G035082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge8 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (-269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-269128504075786345225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH6)) = q11EdgeS003G035082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P04AtanDown ^ 2) 5 0 q11EdgeS003G035082P04AtanH6 q11EdgeS003G035082P04AtanH5 q11EdgeS003G035082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8ed73113234d9d8 : q11EdgeS003G035082P04AtanH4 = N3.frac (828714344448375480503471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanH4_exact : hsum (-q11EdgeS003G035082P04AtanDown ^ 2) 4 2 = q11EdgeS003G035082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge8 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (-269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P04AtanH4 = N3.frac (828714344448375480503471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8ed73113234d9d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-269128504075786345225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-269128504075786345225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH5) = N3.frac (-269128504075786345225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-269128504075786345225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828714344448375480503471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH5)) = N3.frac (828714344448375480503471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828714344448375480503471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828714344448375480503471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH5)) = q11EdgeS003G035082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P04AtanDown ^ 2) 4 1 q11EdgeS003G035082P04AtanH5 q11EdgeS003G035082P04AtanH4 q11EdgeS003G035082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be8c612e37799181 : q11EdgeS003G035082P04AtanH3 = N3.frac (563628871748767352291185062658247356837450231279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanH3_exact : hsum (-q11EdgeS003G035082P04AtanDown ^ 2) 3 3 = q11EdgeS003G035082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge8 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (-269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P04AtanH3 = N3.frac (563628871748767352291185062658247356837450231279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_be8c612e37799181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P04AtanH4 = N3.frac (828714344448375480503471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8ed73113234d9d8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-269128504075786345225 : Int) * (828714344448375480503471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-223030651827537229699454463393245310016775975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH4) = N3.frac (-223030651827537229699454463393245310016775975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-223030651827537229699454463393245310016775975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563628871748767352291185062658247356837450231279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH4)) = N3.frac (563628871748767352291185062658247356837450231279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563628871748767352291185062658247356837450231279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563628871748767352291185062658247356837450231279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH4)) = q11EdgeS003G035082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P04AtanDown ^ 2) 3 2 q11EdgeS003G035082P04AtanH4 q11EdgeS003G035082P04AtanH3 q11EdgeS003G035082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_90ca1b13a6ba0d45 : q11EdgeS003G035082P04AtanH2 = N3.frac (298173445669827949075171378583227118307835665645643377450214498506843133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanH2_exact : hsum (-q11EdgeS003G035082P04AtanDown ^ 2) 2 4 = q11EdgeS003G035082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge8 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (-269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P04AtanH2 = N3.frac (298173445669827949075171378583227118307835665645643377450214498506843133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90ca1b13a6ba0d45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P04AtanH3 = N3.frac (563628871748767352291185062658247356837450231279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_be8c612e37799181
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-269128504075786345225 : Int) * (563628871748767352291185062658247356837450231279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-151688595107668993619296940329309320290598342297298044052466387292775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH3) = N3.frac (-151688595107668993619296940329309320290598342297298044052466387292775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-151688595107668993619296940329309320290598342297298044052466387292775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298173445669827949075171378583227118307835665645643377450214498506843133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH3)) = N3.frac (298173445669827949075171378583227118307835665645643377450214498506843133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298173445669827949075171378583227118307835665645643377450214498506843133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298173445669827949075171378583227118307835665645643377450214498506843133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH3)) = q11EdgeS003G035082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P04AtanDown ^ 2) 2 3 q11EdgeS003G035082P04AtanH3 q11EdgeS003G035082P04AtanH2 q11EdgeS003G035082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb6336b4dab62114 : q11EdgeS003G035082P04AtanH1 = N3.frac (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanH1_exact : hsum (-q11EdgeS003G035082P04AtanDown ^ 2) 1 5 = q11EdgeS003G035082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge8 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (-269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P04AtanH1 = N3.frac (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bb6336b4dab62114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P04AtanH2 = N3.frac (298173445669827949075171378583227118307835665645643377450214498506843133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90ca1b13a6ba0d45
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-269128504075786345225 : Int) * (298173445669827949075171378583227118307835665645643377450214498506843133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-16049394677648709912490083795337242283153289191143149573974392796586772476220578540491717985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH2) = N3.frac (-16049394677648709912490083795337242283153289191143149573974392796586772476220578540491717985) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-16049394677648709912490083795337242283153289191143149573974392796586772476220578540491717985 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH2)) = N3.frac (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH2)) = q11EdgeS003G035082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P04AtanDown ^ 2) 1 4 q11EdgeS003G035082P04AtanH2 q11EdgeS003G035082P04AtanH1 q11EdgeS003G035082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea158604ce0e1bf4 : q11EdgeS003G035082P04AtanH0 = N3.frac (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanH0_exact : hsum (-q11EdgeS003G035082P04AtanDown ^ 2) 0 6 = q11EdgeS003G035082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge8 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (-269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G035082P04AtanH0 = N3.frac (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea158604ce0e1bf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G035082P04AtanH1 = N3.frac (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bb6336b4dab62114
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-269128504075786345225 : Int) * (7512835573854611864935685180565724440963073893798157232777200708017206511449071887513344983711 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-2021918199358843555129597607615020201988898849564400583606679922368495213052254027191720092574974528074043847629975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH1) = N3.frac (-2021918199358843555129597607615020201988898849564400583606679922368495213052254027191720092574974528074043847629975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-2021918199358843555129597607615020201988898849564400583606679922368495213052254027191720092574974528074043847629975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH1)) = N3.frac (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G035082P04AtanDown ^ 2)) * q11EdgeS003G035082P04AtanH1)) = q11EdgeS003G035082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G035082P04AtanDown ^ 2) 0 5 q11EdgeS003G035082P04AtanH1 q11EdgeS003G035082P04AtanH0 q11EdgeS003G035082P04AtanH1_exact hBridge33
theorem q11EdgeS003G035082P04AtanP0_exact : (q11EdgeS003G035082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G035082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G035082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_26f505dadda713c9 : q11EdgeS003G035082P04AtanP1 = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanP1_exact : (q11EdgeS003G035082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G035082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G035082P04AtanP1 = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_26f505dadda713c9
  have hBridge2 : q11EdgeS003G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge10 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (269128504075786345225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04AtanP0 * (q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269128504075786345225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (269128504075786345225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P04AtanP0 * (q11EdgeS003G035082P04AtanDown ^ 2)) = q11EdgeS003G035082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04AtanDown ^ 2) 0 q11EdgeS003G035082P04AtanP0 q11EdgeS003G035082P04AtanP1 q11EdgeS003G035082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6f07676c7da575e : q11EdgeS003G035082P04AtanP2 = N3.frac (72430151706070547433807156922562880300625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanP2_exact : (q11EdgeS003G035082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G035082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G035082P04AtanP2 = N3.frac (72430151706070547433807156922562880300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d6f07676c7da575e
  have hBridge2 : q11EdgeS003G035082P04AtanP1 = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_26f505dadda713c9
  have hBridge3 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge10 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269128504075786345225 : Int) * (269128504075786345225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (72430151706070547433807156922562880300625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04AtanP1 * (q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (72430151706070547433807156922562880300625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72430151706070547433807156922562880300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (72430151706070547433807156922562880300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P04AtanP1 * (q11EdgeS003G035082P04AtanDown ^ 2)) = q11EdgeS003G035082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04AtanDown ^ 2) 1 q11EdgeS003G035082P04AtanP1 q11EdgeS003G035082P04AtanP2 q11EdgeS003G035082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fab48d7c949e4848 : q11EdgeS003G035082P04AtanP3 = N3.frac (19493018378637030631216944403085838851847375553233518033265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanP3_exact : (q11EdgeS003G035082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G035082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G035082P04AtanP3 = N3.frac (19493018378637030631216944403085838851847375553233518033265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fab48d7c949e4848
  have hBridge2 : q11EdgeS003G035082P04AtanP2 = N3.frac (72430151706070547433807156922562880300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d6f07676c7da575e
  have hBridge3 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge10 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72430151706070547433807156922562880300625 : Int) * (269128504075786345225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (19493018378637030631216944403085838851847375553233518033265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04AtanP2 * (q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (19493018378637030631216944403085838851847375553233518033265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19493018378637030631216944403085838851847375553233518033265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (19493018378637030631216944403085838851847375553233518033265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P04AtanP2 * (q11EdgeS003G035082P04AtanDown ^ 2)) = q11EdgeS003G035082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04AtanDown ^ 2) 2 q11EdgeS003G035082P04AtanP2 q11EdgeS003G035082P04AtanP3 q11EdgeS003G035082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3073826c1ad1019e : q11EdgeS003G035082P04AtanP4 = N3.frac (5246126876164394233102247715039971804184656757502731903637380653585331690375390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanP4_exact : (q11EdgeS003G035082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G035082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G035082P04AtanP4 = N3.frac (5246126876164394233102247715039971804184656757502731903637380653585331690375390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3073826c1ad1019e
  have hBridge2 : q11EdgeS003G035082P04AtanP3 = N3.frac (19493018378637030631216944403085838851847375553233518033265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fab48d7c949e4848
  have hBridge3 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge10 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19493018378637030631216944403085838851847375553233518033265625 : Int) * (269128504075786345225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5246126876164394233102247715039971804184656757502731903637380653585331690375390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04AtanP3 * (q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (5246126876164394233102247715039971804184656757502731903637380653585331690375390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5246126876164394233102247715039971804184656757502731903637380653585331690375390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5246126876164394233102247715039971804184656757502731903637380653585331690375390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P04AtanP3 * (q11EdgeS003G035082P04AtanDown ^ 2)) = q11EdgeS003G035082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04AtanDown ^ 2) 3 q11EdgeS003G035082P04AtanP3 q11EdgeS003G035082P04AtanP4 q11EdgeS003G035082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44ddf8bf2567b02d : q11EdgeS003G035082P04AtanP5 = N3.frac (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanP5_exact : (q11EdgeS003G035082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G035082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G035082P04AtanP5 = N3.frac (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_44ddf8bf2567b02d
  have hBridge2 : q11EdgeS003G035082P04AtanP4 = N3.frac (5246126876164394233102247715039971804184656757502731903637380653585331690375390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3073826c1ad1019e
  have hBridge3 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge10 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5246126876164394233102247715039971804184656757502731903637380653585331690375390625 : Int) * (269128504075786345225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04AtanP4 * (q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P04AtanP4 * (q11EdgeS003G035082P04AtanDown ^ 2)) = q11EdgeS003G035082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04AtanDown ^ 2) 4 q11EdgeS003G035082P04AtanP4 q11EdgeS003G035082P04AtanP5 q11EdgeS003G035082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a7dc25816f1a5b3b : q11EdgeS003G035082P04AtanP6 = N3.frac (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanP6_exact : (q11EdgeS003G035082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G035082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G035082P04AtanP6 = N3.frac (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a7dc25816f1a5b3b
  have hBridge2 : q11EdgeS003G035082P04AtanP5 = N3.frac (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_44ddf8bf2567b02d
  have hBridge3 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16405136515 : Int) * (16405136515 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (269128504075786345225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G035082P04AtanDown ^ 2) = (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanDown) := pow_two q11EdgeS003G035082P04AtanDown
  have hBridge10 : (q11EdgeS003G035082P04AtanDown ^ 2) = N3.frac (269128504075786345225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1411882278373901460552180811789011979917884340726405509811231562707646517601874158804797163750478515625 : Int) * (269128504075786345225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G035082P04AtanP5 * (q11EdgeS003G035082P04AtanDown ^ 2)) = N3.frac (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G035082P04AtanP5 * (q11EdgeS003G035082P04AtanDown ^ 2)) = q11EdgeS003G035082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G035082P04AtanDown ^ 2) 5 q11EdgeS003G035082P04AtanP5 q11EdgeS003G035082P04AtanP6 q11EdgeS003G035082P04AtanP5_exact hBridge19
def q11EdgeS003G035082P04AtanSeries : QI := ⟨((27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985 : Rat) / (9009 * 2 ^ 494)), ((27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G035082P04AtanShifted : QI := ⟨((66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G035082P04AtanPositive : QI := ⟨((278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G035082P04AtanValue : QI := ⟨((1392209136339 : Rat) / 1099511627776), ((1392209136341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_77a3ac91efc3e4ca : q11EdgeS003G035082P04AtanSeries.lo = N3.frac (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eedc80b58630a323 : q11EdgeS003G035082P04AtanSeries.hi = N3.frac (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanSeries_exact : atser q11EdgeS003G035082P04AtanRatio = q11EdgeS003G035082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G035082P04AtanRatio q11EdgeS003G035082P04AtanDown q11EdgeS003G035082P04AtanUp q11EdgeS003G035082P04AtanH0 q11EdgeS003G035082P04AtanP6 q11EdgeS003G035082P04AtanSeries
    q11EdgeS003G035082P04AtanDown_exact q11EdgeS003G035082P04AtanUp_exact q11EdgeS003G035082P04AtanH0_exact q11EdgeS003G035082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P04AtanDown = N3.frac (16405136515) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G035082P04AtanUp = N3.frac (65620546061) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G035082P04AtanH0 = N3.frac (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea158604ce0e1bf4
  have hBridge7 : q11EdgeS003G035082P04AtanP6 = N3.frac (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a7dc25816f1a5b3b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16405136515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16405136515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G035082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (16405136515 : Int) * (1704577475181977037326706326729855252730527308302470258221903778149024329014920680579688687072127934164363030982533993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (27963826180754357764939867945317468947234127000637517497857632643729018131546049236806502247619374411511307971287644735793054395 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanH0) = N3.frac (27963826180754357764939867945317468947234127000637517497857632643729018131546049236806502247619374411511307971287644735793054395) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16405136515 : Int) * (379977765509881050487727483533821651922241067236441337950766968108987216436779994685638162809796143432391495544101806640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6233587115854257214662776699489758819447176872753113931871582460780586684035227679838868570788501712328903157326004340997586669921875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanP6) = N3.frac (6233587115854257214662776699489758819447176872753113931871582460780586684035227679838868570788501712328903157326004340997586669921875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6233587115854257214662776699489758819447176872753113931871582460780586684035227679838868570788501712328903157326004340997586669921875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6233587115854257214662776699489758819447176872753113931871582460780586684035227679838868570788501712328903157326004340997586669921875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanP6) / (13 : Rat)) = N3.frac (6233587115854257214662776699489758819447176872753113931871582460780586684035227679838868570788501712328903157326004340997586669921875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((27963826180754357764939867945317468947234127000637517497857632643729018131546049236806502247619374411511307971287644735793054395 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6233587115854257214662776699489758819447176872753113931871582460780586684035227679838868570788501712328903157326004340997586669921875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanH0) - ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanP6) / (13 : Rat))) = N3.frac (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((27963826180754357764939867945317468947234127000637517497857632643729018131546049236806502247619374411511307971287644735793054395 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6233587115854257214662776699489758819447176872753113931871582460780586684035227679838868570788501712328903157326004340997586669921875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (27467530581667712837172016430181390622393351671743244808628013014461009785593978490796768585147067613392167582582696373090993809714974588317006270594735 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanH0) + ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanP6) / (13 : Rat))) = N3.frac (27467530581667712837172016430181390622393351671743244808628013014461009785593978490796768585147067613392167582582696373090993809714974588317006270594735) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65620546061 : Int) * 274877906944 - (16405136515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G035082P04AtanUp - q11EdgeS003G035082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((27467530581667712837172016430181390622393351671743244808628013014461009785593978490796768585147067613392167582582696373090993809714974588317006270594735 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanH0) + ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P04AtanUp - q11EdgeS003G035082P04AtanDown)) = N3.frac (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G035082P04AtanSeries.lo = N3.frac (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77a3ac91efc3e4ca
  have hBridge52 : q11EdgeS003G035082P04AtanSeries.hi = N3.frac (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eedc80b58630a323
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanH0) - ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanP6) / (13 : Rat))) = q11EdgeS003G035082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanH0) + ((q11EdgeS003G035082P04AtanDown * q11EdgeS003G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G035082P04AtanUp - q11EdgeS003G035082P04AtanDown)) = q11EdgeS003G035082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22d144ce93e443cd : q11EdgeS003G035082P04AtanShifted.lo = N3.frac (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21522417548147b8 : q11EdgeS003G035082P04AtanShifted.hi = N3.frac (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanShifted_exact : atanS q11EdgeS003G035082P04AtanReduced = q11EdgeS003G035082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G035082P04AtanReduced q11EdgeS003G035082P04AtanRatio q11EdgeS003G035082P04AtanIndex q11EdgeS003G035082P04AtanSeries q11EdgeS003G035082P04AtanShifted
    q11EdgeS003G035082P04AtanIndex_exact q11EdgeS003G035082P04AtanRatio_exact q11EdgeS003G035082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G035082P04AtanSeries.lo = N3.frac (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77a3ac91efc3e4ca
  have hBridge9 : q11EdgeS003G035082P04AtanSeries.hi = N3.frac (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eedc80b58630a323
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (27467530581667704197420273856180891099784846178937521054840867378645100211580687848903624512321503356720328469719323085231217755872957965661881758875985 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G035082P04AtanSeries.lo) = N3.frac (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (27467530582086790601471480268706757546250185774142729929807664112385870278676754768980039106186789544648506524159458584748648337523180234785626394492591 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G035082P04AtanSeries.hi) = N3.frac (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G035082P04AtanShifted.lo = N3.frac (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22d144ce93e443cd
  have hBridge21 : q11EdgeS003G035082P04AtanShifted.hi = N3.frac (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21522417548147b8
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G035082P04AtanSeries.lo) = q11EdgeS003G035082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G035082P04AtanSeries.hi) = q11EdgeS003G035082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G035082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_039fb0c60dae086e : q11EdgeS003G035082P04AtanPositive.lo = N3.frac (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78d06203c249280b : q11EdgeS003G035082P04AtanPositive.hi = N3.frac (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G035082P04AtanPositive_exact : atanP q11EdgeS003G035082P04AtanMagnitude = q11EdgeS003G035082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G035082P04AtanMagnitude q11EdgeS003G035082P04AtanReduced q11EdgeS003G035082P04AtanShifted q11EdgeS003G035082P04AtanPositive
    q11EdgeS003G035082P04AtanReduced_exact q11EdgeS003G035082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P04AtanMagnitude = N3.frac (8061495604255659918899) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (1 : Int) * 2534309233950000000000 < (8061495604255659918899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527186370305659918898 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G035082P04AtanShifted.lo = N3.frac (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22d144ce93e443cd
  have hBridge24 : q11EdgeS003G035082P04AtanShifted.hi = N3.frac (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_21522417548147b8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (66923624650229175008152465434325109274526014941668714626610149965035336322365547934227576387563240708243173498667776953760527646242208566759752567575977502391050874747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P04AtanShifted.hi) = N3.frac (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (66923624650029339037763686670503923620216031494097816618840904703001000398641237634806871897981970623286213446358615431724778140035214788833756582843569075599361527941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P04AtanShifted.lo) = N3.frac (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G035082P04AtanPositive.lo = N3.frac (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_039fb0c60dae086e
  have hBridge46 : q11EdgeS003G035082P04AtanPositive.hi = N3.frac (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78d06203c249280b
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G035082P04AtanShifted.hi) = q11EdgeS003G035082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G035082P04AtanShifted.lo) = q11EdgeS003G035082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G035082P04AtanValue_exact : atanI q11EdgeS003G035082P04AtanArgument = q11EdgeS003G035082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G035082P04AtanArgument q11EdgeS003G035082P04AtanMagnitude q11EdgeS003G035082P04AtanPositive q11EdgeS003G035082P04AtanValue
    q11EdgeS003G035082P04AtanMagnitude_exact q11EdgeS003G035082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P04AtanArgument = N3.frac (8061495604255659918899) (2534309233950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2534309233950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534309233949999999999 rfl
  have hInt7 : (0 : Int) * 2534309233950000000000 ≤ (8061495604255659918899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8061495604255659918899 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G035082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G035082P04AtanPositive.lo = N3.frac (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_039fb0c60dae086e
  have hBridge10 : q11EdgeS003G035082P04AtanPositive.hi = N3.frac (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78d06203c249280b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1392209136339 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93090606374175388188147517680268624589993968426196033712608794778016419701277255105609615040873999619879457465053060196571464002630185881665081646517645503177601056768 rfl
  have hInt13 : (278207727572638089292029528823026623827816960405551088675197824711344480719161211520508625788350321939556628715207473481267387823459857845914194229953108135885957058693 : Int) * 1099511627776 < ((1392209136339 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126626836514861908784640056094783213288827286786840881116220463419366189634873279829264116853649431381518048960515316878937057973109721636494044881482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G035082P04AtanPositive.lo) = N3.frac (1392209136339) 1099511627776 := root129_rdn_cert (1392209136339 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1392209136341 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93095137783410181797661413170510229325831812526213538311296600677058454409001184816235234038952382155390573531312286058923414711220668105204654727581535917718963748863 rfl
  have hInt17 : (278207727572837925263516894801292995966990881721997245872361176249444001217029668110916243324612344699187957426989252158310124861794693509217732824564216100268442038139 : Int) * 1099511627776 ≤ (1392209136341 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126622305105627115175126160604541608552989442686823376517532657520324154927149350118638497855571048846006932894256091016585107264519239412954471800418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G035082P04AtanPositive.hi) = N3.frac (1392209136341) 1099511627776 := root129_rup_cert (1392209136341 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G035082P04AtanValue.lo = N3.frac (1392209136339) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G035082P04AtanValue.hi = N3.frac (1392209136341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1392209136339 : Int) * 1099511627776 = (1392209136339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G035082P04AtanPositive.lo) = q11EdgeS003G035082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1392209136341 : Int) * 1099511627776 = (1392209136341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G035082P04AtanPositive.hi) = q11EdgeS003G035082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G035082P04 : EV := ⟨⟨((-26402038467 : Rat) / 137438953472), ((-211216307723 : Rat) / 1099511627776)⟩, ⟨((524418894881 : Rat) / 1099511627776), ((1048837789777 : Rat) / 2199023255552)⟩, ⟨((1392209136339 : Rat) / 1099511627776), ((1392209136341 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G035082P04AtU_exact : edge q11EdgeS003G035082P04U q11EdgeS003G035082Y = q11EdgeS003G035082P04 := by
  refine q11Edge082_exact q11EdgeS003G035082P04U q11EdgeS003G035082Y q11EdgeS003G035082P04LogArgument q11EdgeS003G035082P04AtanArgument q11EdgeS003G035082P04LogValue q11EdgeS003G035082P04AtanValue q11EdgeS003G035082P04
    q11EdgeS003G035082P04LogArgument_exact q11EdgeS003G035082P04AtanArgument_exact q11EdgeS003G035082P04LogValue_exact q11EdgeS003G035082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G035082P04U = N3.frac (8061495604255659918899) (5244950450726883005000) := rfl
  have hBridge5 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := rfl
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
  have hInt17 : 0 < (5244950450726883005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5244950450726883004999 rfl
  have hInt18 : (0 : Int) * 5244950450726883005000 ≤ (8061495604255659918899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8061495604255659918899 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G035082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1048990090145376601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048990090145376600 rfl
  have hInt22 : (0 : Int) * 1048990090145376601 ≤ (506861846790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506861846790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G035082P04LogValue.lo = N3.frac (524418894881) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G035082P04LogValue.hi = N3.frac (1048837789777) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (524418894881 : Int) * (1099511627776 : Int) = (524418894881 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.lo) = N3.frac (524418894881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1048837789777 : Int) * (2199023255552 : Int) = (1048837789777 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.hi) = N3.frac (1048837789777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G035082P04AtanValue.lo = N3.frac (1392209136339) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G035082P04AtanValue.hi = N3.frac (1392209136341) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((524418894881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-575092732895 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.lo) - (1 : Rat)) = N3.frac (-575092732895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8061495604255659918899 : Int) * (-575092732895 : Int) * (1153376801536636003046052069376000 : Int) = (-927221507654483371006267993896521 : Int) * 5244950450726883005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.lo) - (1 : Rat))) = N3.frac (-927221507654483371006267993896521) (1153376801536636003046052069376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (506861846790000000 : Int) * (1392209136339 : Int) * (9010756262004968773797281792 : Int) = (5512950734083565933607890625 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.lo) = N3.frac (5512950734083565933607890625) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1153376801536636003046052069376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-927221507654483371006267993896521 : Int) * 9010756262004968773797281792 + (5512950734083565933607890625 : Int) * 1153376801536636003046052069376000) * (1153376801536636003046052069376000 : Int) = (-221563813691786931504457993896521 : Int) * 1153376801536636003046052069376000 * 9010756262004968773797281792 := rfl
  have hBridge57 : ((q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.lo)) = N3.frac (-221563813691786931504457993896521) (1153376801536636003046052069376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1048837789777 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1150185465775 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1150185465775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5244950450726883005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (461350720614654401218420827750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8061495604255659918899 : Int) * (-1150185465775 : Int) * (461350720614654401218420827750400 : Int) = (-370888603056956451039953801607269 : Int) * 5244950450726883005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.hi) - (1 : Rat))) = N3.frac (-370888603056956451039953801607269) (461350720614654401218420827750400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1048990090145376601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (506861846790000000 : Int) * (1392209136341 : Int) * (9010756262004968773797281792 : Int) = (5512950734091485649963984375 : Int) * 1048990090145376601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.hi) = N3.frac (5512950734091485649963984375) (9010756262004968773797281792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (461350720614654401218420827750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9010756262004968773797281792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (461350720614654401218420827750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-370888603056956451039953801607269 : Int) * 9010756262004968773797281792 + (5512950734091485649963984375 : Int) * 461350720614654401218420827750400) * (461350720614654401218420827750400 : Int) = (-88625525471472385761797801607269 : Int) * 461350720614654401218420827750400 * 9010756262004968773797281792 := rfl
  have hBridge77 : ((q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.hi)) = N3.frac (-88625525471472385761797801607269) (461350720614654401218420827750400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1153376801536636003046052069376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-211216307736 : Int) * 1153376801536636003046052069376000 ≤ (-221563813691786931504457993896521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410462676961141795421559879368704 rfl
  have hInt80 : (-221563813691786931504457993896521 : Int) * 1099511627776 < ((-211216307736 : Int)+1) * 1153376801536636003046052069376000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742914124575494207624492190007295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.lo))) = N3.frac (-211216307736) 1099511627776 := root129_rdn_cert (-211216307736 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (461350720614654401218420827750400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-211216307723 : Int)-1) * 461350720614654401218420827750400 < (-88625525471472385761797801607269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392041711272427450072637800185855 rfl
  have hInt84 : (-88625525471472385761797801607269 : Int) * 1099511627776 ≤ (-211216307723 : Int) * 461350720614654401218420827750400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69309009342226951145783027564544 rfl
  have hBridge85 : (rup ((q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.hi))) = N3.frac (-211216307723) 1099511627776 := root129_rup_cert (-211216307723 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G035082P04.g.lo = N3.frac (-26402038467) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-211216307736 : Int) * 137438953472 = (-26402038467 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.lo))) = q11EdgeS003G035082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G035082P04.g.hi = N3.frac (-211216307723) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-211216307723 : Int) * 1099511627776 = (-211216307723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G035082Y * q11EdgeS003G035082P04AtanValue.hi))) = q11EdgeS003G035082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G035082P04.l.lo = N3.frac (524418894881) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (524418894881 : Int) * 1099511627776 = (524418894881 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.lo) = q11EdgeS003G035082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G035082P04.l.hi = N3.frac (1048837789777) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1048837789777 : Int) * 2199023255552 = (1048837789777 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G035082P04LogValue.hi) = q11EdgeS003G035082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G035082P04.a.lo = N3.frac (1392209136339) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1392209136339 : Int) * 1099511627776 = (1392209136339 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G035082P04AtanValue.lo = q11EdgeS003G035082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G035082P04.a.hi = N3.frac (1392209136341) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1392209136341 : Int) * 1099511627776 = (1392209136341 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G035082P04AtanValue.hi = q11EdgeS003G035082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G035082P04_exact : edge (q11EdgeS003G035082X - pinnedEdge 4) q11EdgeS003G035082Y = q11EdgeS003G035082P04 := by
  rw [q11EdgeS003G035082P04U_exact]
  exact q11EdgeS003G035082P04AtU_exact

end Li2Lean.P0.Q11Data
end
