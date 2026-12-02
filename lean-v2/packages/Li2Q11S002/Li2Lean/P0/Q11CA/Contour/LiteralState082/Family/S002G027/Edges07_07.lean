/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P07U : Rat := ((795432147998645335483 : Rat) / 629268234003571725625)
def q11EdgeS002G027082P07LogArgument : Rat := ((646701705781070370555637512583953618843289 : Rat) / 395978510325973902952765349723940281640625)
def q11EdgeS002G027082P07AtanArgument : Rat := ((18498422046480124081 : Rat) / 2750623481250000000)
theorem q11EdgeS002G027082P07U_exact : q11EdgeS002G027082X - pinnedEdge 7 = q11EdgeS002G027082P07U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (36 : Int) * 5034145872028573805000) * (629268234003571725625 : Int) = (795432147998645335483 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 7) = N3.frac (795432147998645335483) (629268234003571725625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P07U = N3.frac (795432147998645335483) (629268234003571725625) := rfl
  have hInt9 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (795432147998645335483 : Int) * 629268234003571725625 = (795432147998645335483 : Int) * 629268234003571725625 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 7) = q11EdgeS002G027082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P07LogArgument_exact : q11EdgeS002G027082P07U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P07LogArgument := by
  have hBridge1 : q11EdgeS002G027082P07U = N3.frac (795432147998645335483) (629268234003571725625) := rfl
  have hInt2 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (795432147998645335483 : Int) * (795432147998645335483 : Int) * (395978510325973902952765349723940281640625 : Int) = (632712302069738816586848450083953618843289 : Int) * 629268234003571725625 * 629268234003571725625 := rfl
  have hBridge6 : (q11EdgeS002G027082P07U * q11EdgeS002G027082P07U) = N3.frac (632712302069738816586848450083953618843289) (395978510325973902952765349723940281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07U ^ 2) = (q11EdgeS002G027082P07U * q11EdgeS002G027082P07U) := pow_two q11EdgeS002G027082P07U
  have hBridge8 : (q11EdgeS002G027082P07U ^ 2) = N3.frac (632712302069738816586848450083953618843289) (395978510325973902952765349723940281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((632712302069738816586848450083953618843289 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 395978510325973902952765349723940281640625) * (395978510325973902952765349723940281640625 : Int) = (646701705781070370555637512583953618843289 : Int) * 395978510325973902952765349723940281640625 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P07U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (646701705781070370555637512583953618843289) (395978510325973902952765349723940281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P07LogArgument = N3.frac (646701705781070370555637512583953618843289) (395978510325973902952765349723940281640625) := rfl
  have hInt23 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646701705781070370555637512583953618843289 : Int) * 395978510325973902952765349723940281640625 = (646701705781070370555637512583953618843289 : Int) * 395978510325973902952765349723940281640625 := rfl
  have hBridge26 : ((q11EdgeS002G027082P07U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P07AtanArgument_exact : q11EdgeS002G027082P07U / q11EdgeS002G027082Y = q11EdgeS002G027082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P07U = N3.frac (795432147998645335483) (629268234003571725625) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2750623481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (795432147998645335483 : Int) * 1006829174405714761 * (2750623481250000000 : Int) = (18498422046480124081 : Int) * 629268234003571725625 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P07U / q11EdgeS002G027082Y) = N3.frac (18498422046480124081) (2750623481250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P07AtanArgument = N3.frac (18498422046480124081) (2750623481250000000) := rfl
  have hInt10 : (2750623481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2750623481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18498422046480124081 : Int) * 2750623481250000000 = (18498422046480124081 : Int) * 2750623481250000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P07U / q11EdgeS002G027082Y) = q11EdgeS002G027082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P07LogK : Int := 1
def q11EdgeS002G027082P07LogDown : Rat := ((448923380099 : Rat) / 549755813888)
def q11EdgeS002G027082P07LogUp : Rat := ((897846760199 : Rat) / 1099511627776)
def q11EdgeS002G027082P07LogY : Rat := ((-100832433789 : Rat) / 998679193987)
theorem q11EdgeS002G027082P07LogK_exact : logRed q11EdgeS002G027082P07LogArgument = q11EdgeS002G027082P07LogK := by
  have hBridge1 : q11EdgeS002G027082P07LogArgument = N3.frac (646701705781070370555637512583953618843289) (395978510325973902952765349723940281640625) := rfl
  have hInt2 : (395978510325973902952765349723940281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-45781358313143423147617217964199487491391 : Int) * 646701705781070370555637512583953618843289 + (74768912307164153925899969392384428489000 : Int) * 395978510325973902952765349723940281640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P07LogArgument.num = (646701705781070370555637512583953618843289 : Int) ∧ q11EdgeS002G027082P07LogArgument.den = (395978510325973902952765349723940281640625 : Nat) := N3.canonical hInt2 (-45781358313143423147617217964199487491391) (74768912307164153925899969392384428489000) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 646701705781070370555637512583953618843289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (646701705781070370555637512583953618843289 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 646701705781070370555637512583953618843289 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395978510325973902952765349723940281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395978510325973902952765349723940281640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395978510325973902952765349723940281640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646701705781070370555637512583953618843289 : Int) * 1 * (395978510325973902952765349723940281640625 : Int) = (646701705781070370555637512583953618843289 : Int) * 395978510325973902952765349723940281640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P07LogArgument / pow2z (0 : Int)) = N3.frac (646701705781070370555637512583953618843289) (395978510325973902952765349723940281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (395978510325973902952765349723940281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395978510325973902952765349723940281640624 rfl
  have hInt41 : (4 : Int) * 395978510325973902952765349723940281640625 < (646701705781070370555637512583953618843289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356191076039315499855851138856099729967366 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G027082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 646701705781070370555637512583953618843289 : Int) - (Nat.log2 395978510325973902952765349723940281640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G027082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G027082P07LogDown_exact : rdn (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK) = q11EdgeS002G027082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogArgument = N3.frac (646701705781070370555637512583953618843289) (395978510325973902952765349723940281640625) := rfl
  have hInt10 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791957020651947805905530699447880563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646701705781070370555637512583953618843289 : Int) * 1 * (791957020651947805905530699447880563281250 : Int) = (646701705781070370555637512583953618843289 : Int) * 395978510325973902952765349723940281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK) = N3.frac (646701705781070370555637512583953618843289) (791957020651947805905530699447880563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791957020651947805905530699447880563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897846760198 : Int) * 791957020651947805905530699447880563281250 ≤ (646701705781070370555637512583953618843289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448597306757232885482096212344921863907764 rfl
  have hInt18 : (646701705781070370555637512583953618843289 : Int) * 1099511627776 < ((897846760198 : Int)+1) * 791957020651947805905530699447880563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343359713894714920423434487102958699373485 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK)) = N3.frac (897846760198) 1099511627776 := root129_rdn_cert (897846760198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P07LogDown = N3.frac (448923380099) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897846760198 : Int) * 549755813888 = (448923380099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK)) = q11EdgeS002G027082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P07LogUp_exact : rup (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK) = q11EdgeS002G027082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogArgument = N3.frac (646701705781070370555637512583953618843289) (395978510325973902952765349723940281640625) := rfl
  have hInt10 : (395978510325973902952765349723940281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791957020651947805905530699447880563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646701705781070370555637512583953618843289 : Int) * 1 * (791957020651947805905530699447880563281250 : Int) = (646701705781070370555637512583953618843289 : Int) * 395978510325973902952765349723940281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK) = N3.frac (646701705781070370555637512583953618843289) (791957020651947805905530699447880563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791957020651947805905530699447880563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897846760199 : Int)-1) * 791957020651947805905530699447880563281250 < (646701705781070370555637512583953618843289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448597306757232885482096212344921863907763 rfl
  have hInt18 : (646701705781070370555637512583953618843289 : Int) * 1099511627776 ≤ (897846760199 : Int) * 791957020651947805905530699447880563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343359713894714920423434487102958699373486 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK)) = N3.frac (897846760199) 1099511627776 := root129_rup_cert (897846760199 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P07LogUp = N3.frac (897846760199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897846760199 : Int) * 1099511627776 = (897846760199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P07LogArgument / pow2z q11EdgeS002G027082P07LogK)) = q11EdgeS002G027082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P07LogY_exact : logCoordinate q11EdgeS002G027082P07LogDown = q11EdgeS002G027082P07LogY := by
  have hBridge1 : q11EdgeS002G027082P07LogDown = N3.frac (448923380099) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((448923380099 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100832433789 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P07LogDown - (1 : Rat)) = N3.frac (-100832433789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((448923380099 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (998679193987 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P07LogDown + (1 : Rat)) = N3.frac (998679193987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100832433789 : Int) * 549755813888 * (998679193987 : Int) = (-100832433789 : Int) * 549755813888 * (998679193987 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P07LogDown - (1 : Rat)) / (q11EdgeS002G027082P07LogDown + (1 : Rat))) = N3.frac (-100832433789) (998679193987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P07LogDown = ((q11EdgeS002G027082P07LogDown - (1 : Rat)) / (q11EdgeS002G027082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P07LogDown = N3.frac (-100832433789) (998679193987) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt23 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100832433789 : Int) * 998679193987 = (-100832433789 : Int) * 998679193987 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P07LogDown = q11EdgeS002G027082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P07LogH0 : Rat := ((381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948 : Rat) / 379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865)
def q11EdgeS002G027082P07LogH1 : Rat := ((383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369 : Rat) / 1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755)
def q11EdgeS002G027082P07LogH2 : Rat := ((76952492503686561509953639614719133359565082240027530218271596302782985568 : Rat) / 381958995037547216348659761119559937898486365412986945151197469984943301465)
def q11EdgeS002G027082P07LogH3 : Rat := ((11029479413388108321556330667574287170080465188455 : Rat) / 76593997010719818185930966247383440954021331055197)
def q11EdgeS002G027082P07LogH4 : Rat := ((11062466074862081366586548 : Rat) / 98738653117749873718660731)
def q11EdgeS002G027082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P07LogP1 : Rat := ((10167179703813068896521 : Rat) / 997360132502523976956169)
def q11EdgeS002G027082P07LogP2 : Rat := ((103371543129628403373358918057015876605903441 : Rat) / 994727233905452184232869691524460272130147156561)
def q11EdgeS002G027082P07LogP3 : Rat := ((1050997055259395187213991447394888026850186355467197432568146828761 : Rat) / 992101285811810951554960418492363475061003546527238818574538883077774809)
def q11EdgeS002G027082P07LogP4 : Rat := ((10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481 : Rat) / 989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721)
def q11EdgeS002G027082P07LogP5 : Rat := ((108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601 : Rat) / 986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849)
def q11EdgeS002G027082P07LogP6 : Rat := ((1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121 : Rat) / 984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481)
theorem q11EdgeS002G027082P07LogH6_exact : hsum (q11EdgeS002G027082P07LogY ^ 2) 6 0 = q11EdgeS002G027082P07LogH6 := by
  have hBridge1 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt2 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge6 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge8 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P07LogH5_exact : hsum (q11EdgeS002G027082P07LogY ^ 2) 5 1 = q11EdgeS002G027082P07LogH5 := by
  have hBridge1 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt2 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge6 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge8 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10167179703813068896521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 997360132502523976956169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH6)) = q11EdgeS002G027082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 5 0 q11EdgeS002G027082P07LogH6 q11EdgeS002G027082P07LogH5 q11EdgeS002G027082P07LogH6_exact hBridge32
theorem q11EdgeS002G027082P07LogH4_exact : hsum (q11EdgeS002G027082P07LogY ^ 2) 4 2 = q11EdgeS002G027082P07LogH4 := by
  have hBridge1 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt2 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge6 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge8 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogH4 = N3.frac (11062466074862081366586548) (98738653117749873718660731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10970961457527763746517859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10167179703813068896521 : Int) * (1 : Int) * (10970961457527763746517859 : Int) = (10167179703813068896521 : Int) * 997360132502523976956169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH5) = N3.frac (10167179703813068896521) (10970961457527763746517859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10970961457527763746517859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98738653117749873718660731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10970961457527763746517859 + (10167179703813068896521 : Int) * 9) * (98738653117749873718660731 : Int) = (11062466074862081366586548 : Int) * 9 * 10970961457527763746517859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH5)) = N3.frac (11062466074862081366586548) (98738653117749873718660731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98738653117749873718660731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98738653117749873718660731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11062466074862081366586548 : Int) * 98738653117749873718660731 = (11062466074862081366586548 : Int) * 98738653117749873718660731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH5)) = q11EdgeS002G027082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 4 1 q11EdgeS002G027082P07LogH5 q11EdgeS002G027082P07LogH4 q11EdgeS002G027082P07LogH5_exact hBridge32
theorem q11EdgeS002G027082P07LogH3_exact : hsum (q11EdgeS002G027082P07LogY ^ 2) 3 3 = q11EdgeS002G027082P07LogH3 := by
  have hBridge1 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt2 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge6 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge8 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogH3 = N3.frac (11029479413388108321556330667574287170080465188455) (76593997010719818185930966247383440954021331055197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P07LogH4 = N3.frac (11062466074862081366586548) (98738653117749873718660731) := rfl
  have hInt19 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98738653117749873718660731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10941999572959974026561566606769062993431618722171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10167179703813068896521 : Int) * (11062466074862081366586548 : Int) * (10941999572959974026561566606769062993431618722171 : Int) = (12497120061162042142109151543603453806978066612 : Int) * 997360132502523976956169 * 98738653117749873718660731 := rfl
  have hBridge23 : ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH4) = N3.frac (12497120061162042142109151543603453806978066612) (10941999572959974026561566606769062993431618722171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10941999572959974026561566606769062993431618722171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76593997010719818185930966247383440954021331055197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10941999572959974026561566606769062993431618722171 + (12497120061162042142109151543603453806978066612 : Int) * 7) * (76593997010719818185930966247383440954021331055197 : Int) = (11029479413388108321556330667574287170080465188455 : Int) * 7 * 10941999572959974026561566606769062993431618722171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH4)) = N3.frac (11029479413388108321556330667574287170080465188455) (76593997010719818185930966247383440954021331055197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76593997010719818185930966247383440954021331055197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76593997010719818185930966247383440954021331055197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11029479413388108321556330667574287170080465188455 : Int) * 76593997010719818185930966247383440954021331055197 = (11029479413388108321556330667574287170080465188455 : Int) * 76593997010719818185930966247383440954021331055197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH4)) = q11EdgeS002G027082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 3 2 q11EdgeS002G027082P07LogH4 q11EdgeS002G027082P07LogH3 q11EdgeS002G027082P07LogH4_exact hBridge32
theorem q11EdgeS002G027082P07LogH2_exact : hsum (q11EdgeS002G027082P07LogY ^ 2) 2 4 = q11EdgeS002G027082P07LogH2 := by
  have hBridge1 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt2 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge6 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge8 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogH2 = N3.frac (76952492503686561509953639614719133359565082240027530218271596302782985568) (381958995037547216348659761119559937898486365412986945151197469984943301465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P07LogH3 = N3.frac (11029479413388108321556330667574287170080465188455) (76593997010719818185930966247383440954021331055197) := rfl
  have hInt19 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76593997010719818185930966247383440954021331055197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76391799007509443269731952223911987579697273082597389030239493996988660293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10167179703813068896521 : Int) * (11029479413388108321556330667574287170080465188455 : Int) * (76391799007509443269731952223911987579697273082597389030239493996988660293 : Int) = (112138699235423648044337478161429155973561831486028237606420461158865055 : Int) * 997360132502523976956169 * 76593997010719818185930966247383440954021331055197 := rfl
  have hBridge23 : ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH3) = N3.frac (112138699235423648044337478161429155973561831486028237606420461158865055) (76391799007509443269731952223911987579697273082597389030239493996988660293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76391799007509443269731952223911987579697273082597389030239493996988660293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381958995037547216348659761119559937898486365412986945151197469984943301465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76391799007509443269731952223911987579697273082597389030239493996988660293 + (112138699235423648044337478161429155973561831486028237606420461158865055 : Int) * 5) * (381958995037547216348659761119559937898486365412986945151197469984943301465 : Int) = (76952492503686561509953639614719133359565082240027530218271596302782985568 : Int) * 5 * 76391799007509443269731952223911987579697273082597389030239493996988660293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH3)) = N3.frac (76952492503686561509953639614719133359565082240027530218271596302782985568) (381958995037547216348659761119559937898486365412986945151197469984943301465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381958995037547216348659761119559937898486365412986945151197469984943301465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381958995037547216348659761119559937898486365412986945151197469984943301465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76952492503686561509953639614719133359565082240027530218271596302782985568 : Int) * 381958995037547216348659761119559937898486365412986945151197469984943301465 = (76952492503686561509953639614719133359565082240027530218271596302782985568 : Int) * 381958995037547216348659761119559937898486365412986945151197469984943301465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH3)) = q11EdgeS002G027082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 2 3 q11EdgeS002G027082P07LogH3 q11EdgeS002G027082P07LogH2 q11EdgeS002G027082P07LogH3_exact hBridge32
theorem q11EdgeS002G027082P07LogH1_exact : hsum (q11EdgeS002G027082P07LogY ^ 2) 1 5 = q11EdgeS002G027082P07LogH1 := by
  have hBridge1 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt2 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge6 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge8 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogH1 = N3.frac (383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369) (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P07LogH2 = N3.frac (76952492503686561509953639614719133359565082240027530218271596302782985568) (381958995037547216348659761119559937898486365412986945151197469984943301465) := rfl
  have hInt19 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381958995037547216348659761119559937898486365412986945151197469984943301465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (380950673901178989874181704146609957182239290501485853119855959866293077297897895044791676458487585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10167179703813068896521 : Int) * (76952492503686561509953639614719133359565082240027530218271596302782985568 : Int) * (380950673901178989874181704146609957182239290501485853119855959866293077297897895044791676458487585 : Int) = (782389819941309339022374634253103910058527702408340700333811932522296082358492471781107628408928 : Int) * 997360132502523976956169 * 381958995037547216348659761119559937898486365412986945151197469984943301465 := rfl
  have hBridge23 : ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH2) = N3.frac (782389819941309339022374634253103910058527702408340700333811932522296082358492471781107628408928) (380950673901178989874181704146609957182239290501485853119855959866293077297897895044791676458487585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (380950673901178989874181704146609957182239290501485853119855959866293077297897895044791676458487585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 380950673901178989874181704146609957182239290501485853119855959866293077297897895044791676458487585 + (782389819941309339022374634253103910058527702408340700333811932522296082358492471781107628408928 : Int) * 3) * (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 : Int) = (383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369 : Int) * 3 * 380950673901178989874181704146609957182239290501485853119855959866293077297897895044791676458487585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH2)) = N3.frac (383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369) (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369 : Int) * 1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 = (383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369 : Int) * 1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH2)) = q11EdgeS002G027082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 1 4 q11EdgeS002G027082P07LogH2 q11EdgeS002G027082P07LogH1 q11EdgeS002G027082P07LogH2_exact hBridge32
theorem q11EdgeS002G027082P07LogH0_exact : hsum (q11EdgeS002G027082P07LogY ^ 2) 0 6 = q11EdgeS002G027082P07LogH0 := by
  have hBridge1 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt2 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge6 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge8 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P07LogH0 = N3.frac (381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948) (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P07LogH1 = N3.frac (383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369) (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755) := rfl
  have hInt19 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10167179703813068896521 : Int) * (383297843361002917891248828049369268912414873608710875220857395663859965544973372460134999343714369 : Int) * (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) = (1299019351178436574349363464719927721914329510684820415207749730633397299059683039525754774103940316035112436066747270083 : Int) * 997360132502523976956169 * 1142852021703536969622545112439829871546717871504457559359567879598879231893693685134375029375462755 := rfl
  have hBridge23 : ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH1) = N3.frac (1299019351178436574349363464719927721914329510684820415207749730633397299059683039525754774103940316035112436066747270083) (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 + (1299019351178436574349363464719927721914329510684820415207749730633397299059683039525754774103940316035112436066747270083 : Int) * 1) * (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) = (381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948 : Int) * 1 * 379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH1)) = N3.frac (381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948) (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948 : Int) * 379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 = (381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948 : Int) * 379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P07LogY ^ 2) * q11EdgeS002G027082P07LogH1)) = q11EdgeS002G027082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 0 5 q11EdgeS002G027082P07LogH1 q11EdgeS002G027082P07LogH0 q11EdgeS002G027082P07LogH1_exact hBridge32
theorem q11EdgeS002G027082P07LogP0_exact : (q11EdgeS002G027082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P07LogP0 := by
  have hBridge1 : q11EdgeS002G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P07LogP1_exact : (q11EdgeS002G027082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P07LogP1 := by
  have hBridge1 : q11EdgeS002G027082P07LogP1 = N3.frac (10167179703813068896521) (997360132502523976956169) := rfl
  have hBridge2 : q11EdgeS002G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt4 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge8 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge10 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10167179703813068896521 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 1 * 997360132502523976956169 := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogP0 * (q11EdgeS002G027082P07LogY ^ 2)) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10167179703813068896521 : Int) * 997360132502523976956169 = (10167179703813068896521 : Int) * 997360132502523976956169 := rfl
  have hBridge19 : (q11EdgeS002G027082P07LogP0 * (q11EdgeS002G027082P07LogY ^ 2)) = q11EdgeS002G027082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 0 q11EdgeS002G027082P07LogP0 q11EdgeS002G027082P07LogP1 q11EdgeS002G027082P07LogP0_exact hBridge19
theorem q11EdgeS002G027082P07LogP2_exact : (q11EdgeS002G027082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P07LogP2 := by
  have hBridge1 : q11EdgeS002G027082P07LogP2 = N3.frac (103371543129628403373358918057015876605903441) (994727233905452184232869691524460272130147156561) := rfl
  have hBridge2 : q11EdgeS002G027082P07LogP1 = N3.frac (10167179703813068896521) (997360132502523976956169) := rfl
  have hBridge3 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt4 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge8 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge10 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge9.trans hBridge8
  have hInt11 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994727233905452184232869691524460272130147156561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10167179703813068896521 : Int) * (10167179703813068896521 : Int) * (994727233905452184232869691524460272130147156561 : Int) = (103371543129628403373358918057015876605903441 : Int) * 997360132502523976956169 * 997360132502523976956169 := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogP1 * (q11EdgeS002G027082P07LogY ^ 2)) = N3.frac (103371543129628403373358918057015876605903441) (994727233905452184232869691524460272130147156561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994727233905452184232869691524460272130147156561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994727233905452184232869691524460272130147156561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103371543129628403373358918057015876605903441 : Int) * 994727233905452184232869691524460272130147156561 = (103371543129628403373358918057015876605903441 : Int) * 994727233905452184232869691524460272130147156561 := rfl
  have hBridge19 : (q11EdgeS002G027082P07LogP1 * (q11EdgeS002G027082P07LogY ^ 2)) = q11EdgeS002G027082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 1 q11EdgeS002G027082P07LogP1 q11EdgeS002G027082P07LogP2 q11EdgeS002G027082P07LogP1_exact hBridge19
theorem q11EdgeS002G027082P07LogP3_exact : (q11EdgeS002G027082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P07LogP3 := by
  have hBridge1 : q11EdgeS002G027082P07LogP3 = N3.frac (1050997055259395187213991447394888026850186355467197432568146828761) (992101285811810951554960418492363475061003546527238818574538883077774809) := rfl
  have hBridge2 : q11EdgeS002G027082P07LogP2 = N3.frac (103371543129628403373358918057015876605903441) (994727233905452184232869691524460272130147156561) := rfl
  have hBridge3 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt4 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge8 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge10 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge9.trans hBridge8
  have hInt11 : (994727233905452184232869691524460272130147156561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992101285811810951554960418492363475061003546527238818574538883077774809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103371543129628403373358918057015876605903441 : Int) * (10167179703813068896521 : Int) * (992101285811810951554960418492363475061003546527238818574538883077774809 : Int) = (1050997055259395187213991447394888026850186355467197432568146828761 : Int) * 994727233905452184232869691524460272130147156561 * 997360132502523976956169 := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogP2 * (q11EdgeS002G027082P07LogY ^ 2)) = N3.frac (1050997055259395187213991447394888026850186355467197432568146828761) (992101285811810951554960418492363475061003546527238818574538883077774809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992101285811810951554960418492363475061003546527238818574538883077774809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992101285811810951554960418492363475061003546527238818574538883077774809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050997055259395187213991447394888026850186355467197432568146828761 : Int) * 992101285811810951554960418492363475061003546527238818574538883077774809 = (1050997055259395187213991447394888026850186355467197432568146828761 : Int) * 992101285811810951554960418492363475061003546527238818574538883077774809 := rfl
  have hBridge19 : (q11EdgeS002G027082P07LogP2 * (q11EdgeS002G027082P07LogY ^ 2)) = q11EdgeS002G027082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 2 q11EdgeS002G027082P07LogP2 q11EdgeS002G027082P07LogP3 q11EdgeS002G027082P07LogP2_exact hBridge19
theorem q11EdgeS002G027082P07LogP4_exact : (q11EdgeS002G027082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P07LogP4 := by
  have hBridge1 : q11EdgeS002G027082P07LogP4 = N3.frac (10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481) (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721) := rfl
  have hBridge2 : q11EdgeS002G027082P07LogP3 = N3.frac (1050997055259395187213991447394888026850186355467197432568146828761) (992101285811810951554960418492363475061003546527238818574538883077774809) := rfl
  have hBridge3 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt4 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge8 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge10 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge9.trans hBridge8
  have hInt11 : (992101285811810951554960418492363475061003546527238818574538883077774809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1050997055259395187213991447394888026850186355467197432568146828761 : Int) * (10167179703813068896521 : Int) * (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 : Int) = (10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481 : Int) * 992101285811810951554960418492363475061003546527238818574538883077774809 * 997360132502523976956169 := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogP3 * (q11EdgeS002G027082P07LogY ^ 2)) = N3.frac (10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481) (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481 : Int) * 989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 = (10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481 : Int) * 989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 := rfl
  have hBridge19 : (q11EdgeS002G027082P07LogP3 * (q11EdgeS002G027082P07LogY ^ 2)) = q11EdgeS002G027082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 3 q11EdgeS002G027082P07LogP3 q11EdgeS002G027082P07LogP4 q11EdgeS002G027082P07LogP3_exact hBridge19
theorem q11EdgeS002G027082P07LogP5_exact : (q11EdgeS002G027082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P07LogP5 := by
  have hBridge1 : q11EdgeS002G027082P07LogP5 = N3.frac (108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601) (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849) := rfl
  have hBridge2 : q11EdgeS002G027082P07LogP4 = N3.frac (10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481) (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721) := rfl
  have hBridge3 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt4 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge8 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge10 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge9.trans hBridge8
  have hInt11 : (989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10685675929000625163464555865854836006974226963201068858123498473613283287177611815640481 : Int) * (10167179703813068896521 : Int) * (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 : Int) = (108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601 : Int) * 989482269873192181491381049731454434239582572731132086025599895756605395578955571544913445346721 * 997360132502523976956169 := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogP4 * (q11EdgeS002G027082P07LogY ^ 2)) = N3.frac (108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601) (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601 : Int) * 986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 = (108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601 : Int) * 986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 := rfl
  have hBridge19 : (q11EdgeS002G027082P07LogP4 * (q11EdgeS002G027082P07LogY ^ 2)) = q11EdgeS002G027082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 4 q11EdgeS002G027082P07LogP4 q11EdgeS002G027082P07LogP5 q11EdgeS002G027082P07LogP4_exact hBridge19
theorem q11EdgeS002G027082P07LogP6_exact : (q11EdgeS002G027082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P07LogP6 := by
  have hBridge1 : q11EdgeS002G027082P07LogP6 = N3.frac (1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121) (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481) := rfl
  have hBridge2 : q11EdgeS002G027082P07LogP5 = N3.frac (108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601) (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849) := rfl
  have hBridge3 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hInt4 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge8 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge10 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge9.trans hBridge8
  have hInt11 : (986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108643187426859015972461439403206151077647876038935187779275518278594665319262115085986148755836040175527666601 : Int) * (10167179703813068896521 : Int) * (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 : Int) = (1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121 : Int) * 986870167789625142777905583980004668911711935861602123789512771247506530170346043633257518005017179347193279606424871849 * 997360132502523976956169 := rfl
  have hBridge15 : (q11EdgeS002G027082P07LogP5 * (q11EdgeS002G027082P07LogY ^ 2)) = N3.frac (1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121) (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121 : Int) * 984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 = (1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121 : Int) * 984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 := rfl
  have hBridge19 : (q11EdgeS002G027082P07LogP5 * (q11EdgeS002G027082P07LogY ^ 2)) = q11EdgeS002G027082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07LogY ^ 2) 5 q11EdgeS002G027082P07LogP5 q11EdgeS002G027082P07LogP6 q11EdgeS002G027082P07LogP5_exact hBridge19
def q11EdgeS002G027082P07LogPositive : QI := ⟨((33708635289 : Rat) / 68719476736), ((269669082313 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082P07LogPositive_exact : logPos q11EdgeS002G027082P07LogArgument q11EdgeS002G027082P07LogK = q11EdgeS002G027082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P07LogArgument q11EdgeS002G027082P07LogK q11EdgeS002G027082P07LogDown q11EdgeS002G027082P07LogUp q11EdgeS002G027082P07LogY q11EdgeS002G027082P07LogH0 q11EdgeS002G027082P07LogP6 q11EdgeS002G027082P07LogPositive
    q11EdgeS002G027082P07LogDown_exact q11EdgeS002G027082P07LogUp_exact q11EdgeS002G027082P07LogY_exact q11EdgeS002G027082P07LogH0_exact q11EdgeS002G027082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P07LogDown = N3.frac (448923380099) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082P07LogUp = N3.frac (897846760199) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P07LogY = N3.frac (-100832433789) (998679193987) := rfl
  have hBridge7 : q11EdgeS002G027082P07LogH0 = N3.frac (381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948) (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865) := rfl
  have hBridge8 : q11EdgeS002G027082P07LogP6 = N3.frac (1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121) (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (448923380099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448923380098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (998679193987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998679193986 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100832433789 : Int) * 1 < (0 : Int) * 998679193987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100832433788 rfl
  have hBridge16 : q11EdgeS002G027082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082P07LogY) = N3.frac (100832433789) (998679193987) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100832433789) (998679193987))
  have hInt18 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100832433789 : Int) * (381244033950184116543843013297021725252923424817401638074170166660923411414642909838329899206035554364704525084540322931948 : Int) * (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 : Int) = (-38441763810733208055766510153882189702459950511587770086133904800956655095066988031351696256031623704658978984135601739536325062790972 : Int) * 998679193987 * 379945014599005679969493649832301797531009095306716817658962416930290014115583226798804144431931614048669412648473575661865 := rfl
  have hBridge22 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0) = N3.frac (-38441763810733208055766510153882189702459950511587770086133904800956655095066988031351696256031623704658978984135601739536325062790972) (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38441763810733208055766510153882189702459950511587770086133904800956655095066988031351696256031623704658978984135601739536325062790972 : Int) * (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 : Int) = (-76883527621466416111533020307764379404919901023175540172267809601913310190133976062703392512063247409317957968271203479072650125581944 : Int) * 1 * 379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) = N3.frac (-76883527621466416111533020307764379404919901023175540172267809601913310190133976062703392512063247409317957968271203479072650125581944) (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (982964938230165870021181998325864123622613240320213897971826247191059291737886988369460470350190609542663830486101135863182837748569661011556084372081489747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100832433789 : Int) * (1104594810163920180753443195164211148621201196290304652481120123046466650757687121424858227448398155468515615424956702535181056795121 : Int) * (982964938230165870021181998325864123622613240320213897971826247191059291737886988369460470350190609542663830486101135863182837748569661011556084372081489747 : Int) = (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469 : Int) * 998679193987 * 984264961309448602088534979685393424105442367745557187158660772724701303613328411161866800336379970630525391824972740902928516782845614914986481 := rfl
  have hBridge32 : ((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) = N3.frac (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469) (982964938230165870021181998325864123622613240320213897971826247191059291737886988369460470350190609542663830486101135863182837748569661011556084372081489747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (998679193987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100832433789 : Int) * (-100832433789 : Int) * (997360132502523976956169 : Int) = (10167179703813068896521 : Int) * 998679193987 * 998679193987 := rfl
  have hBridge37 : (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) = N3.frac (10167179703813068896521) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082P07LogY ^ 2) = (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogY) := pow_two q11EdgeS002G027082P07LogY
  have hBridge39 : (q11EdgeS002G027082P07LogY ^ 2) = N3.frac (10167179703813068896521) (997360132502523976956169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 997360132502523976956169 - (10167179703813068896521 : Int) * 1) * (997360132502523976956169 : Int) = (987192952798710908059648 : Int) * 1 * 997360132502523976956169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2)) = N3.frac (987192952798710908059648) (997360132502523976956169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (982964938230165870021181998325864123622613240320213897971826247191059291737886988369460470350190609542663830486101135863182837748569661011556084372081489747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (997360132502523976956169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (972944504443167352662980766875927101596436916632230522504466171604215782240189892189486932069347432963573848297236708176686575356388750976533838816318849024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (987192952798710908059648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469 : Int) * 997360132502523976956169 * (972944504443167352662980766875927101596436916632230522504466171604215782240189892189486932069347432963573848297236708176686575356388750976533838816318849024 : Int) = (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469 : Int) * 982964938230165870021181998325864123622613240320213897971826247191059291737886988369460470350190609542663830486101135863182837748569661011556084372081489747 * (987192952798710908059648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))) = N3.frac (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469) (972944504443167352662980766875927101596436916632230522504466171604215782240189892189486932069347432963573848297236708176686575356388750976533838816318849024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (972944504443167352662980766875927101596436916632230522504466171604215782240189892189486932069347432963573848297236708176686575356388750976533838816318849024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469 : Int) * (486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 : Int) = (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469 : Int) * 1 * 972944504443167352662980766875927101596436916632230522504466171604215782240189892189486932069347432963573848297236708176686575356388750976533838816318849024 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2)))) = N3.frac (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469) (486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G027082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G027082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G027082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((897846760199 : Int) * 549755813888 - (448923380099 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G027082P07LogUp - q11EdgeS002G027082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897846760198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448923380099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (897846760198 : Int) = (1 : Int) * 1099511627776 * (448923380099 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082P07LogUp - q11EdgeS002G027082P07LogDown) / q11EdgeS002G027082P07LogDown) = N3.frac (1) (897846760198) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76883527621466416111533020307764379404919901023175540172267809601913310190133976062703392512063247409317957968271203479072650125581944 : Int) * 486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 - (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469 : Int) * 379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755) * (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) = (-37949438327151221934165474566062794919851679118612961436228124291522976752361545742500167084897040154359550706925831774247145759440892678829823096074668133421 : Int) * 379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 * 486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) = N3.frac (-37949438327151221934165474566062794919851679118612961436228124291522976752361545742500167084897040154359550706925831774247145759440892678829823096074668133421) (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37949438327151221934165474566062794919851679118612961436228124291522976752361545742500167084897040154359550706925831774247145759440892678829823096074668133421 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120) * (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 : Int) = (8761535324224771956794108344457295179524109279908672237608965075444169261274490131866888102739386529880127347600408060070804256984439956096899555767031349029552406181530979 : Int) * 187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) + ((q11EdgeS002G027082P07LogK : Rat) * L2.lo)) = N3.frac (8761535324224771956794108344457295179524109279908672237608965075444169261274490131866888102739386529880127347600408060070804256984439956096899555767031349029552406181530979) (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76883527621466416111533020307764379404919901023175540172267809601913310190133976062703392512063247409317957968271203479072650125581944 : Int) * 486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 + (111378983059526505862502473110167925625762908266589736293941199379638381532921073353850020557902509425388829066449533806570412352421086770743469 : Int) * 379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755) * (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) = (-37949438327065460117209639156548668015556849815881123996862850194576642028839224188719817858414575638529965774668282375865979618409833461318458859261195662291 : Int) * 379443180939113940483568788963037976875199429939678016006910234786667474063105509595846341176756598303629134813598293507859198253205755 * 486472252221583676331490383437963550798218458316115261252233085802107891120094946094743466034673716481786924148618354088343287678194375488266919408159424512 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) = N3.frac (-37949438327065460117209639156548668015556849815881123996862850194576642028839224188719817858414575638529965774668282375865979618409833461318458859261195662291) (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897846760198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37949438327065460117209639156548668015556849815881123996862850194576642028839224188719817858414575638529965774668282375865979618409833461318458859261195662291 : Int) * 897846760198 + (1 : Int) * 187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120) * (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) = (-37949438326856859022448204924024556863689640361355045811254048872142102000881922641465038158713894139292151023299796460712420613392532421258260581516045136851 : Int) * 187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 * 897846760198 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) + ((q11EdgeS002G027082P07LogUp - q11EdgeS002G027082P07LogDown) / q11EdgeS002G027082P07LogDown)) = N3.frac (-37949438326856859022448204924024556863689640361355045811254048872142102000881922641465038158713894139292151023299796460712420613392532421258260581516045136851) (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37949438326856859022448204924024556863689640361355045811254048872142102000881922641465038158713894139292151023299796460712420613392532421258260581516045136851 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120) * (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 : Int) = (8761535324252844591672701928436286475486410777833622989107319942028239383713086174411151986736767985236141210024246169504952388530992454332180039042895743325529308568400541 : Int) * 187291817105309715387623797623615967057314106451704375582109738033811538081236554246476234423349380845487965797218066324012165756104834562982763972141378437120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) + ((q11EdgeS002G027082P07LogUp - q11EdgeS002G027082P07LogDown) / q11EdgeS002G027082P07LogDown)) + ((q11EdgeS002G027082P07LogK : Rat) * L2.hi)) = N3.frac (8761535324252844591672701928436286475486410777833622989107319942028239383713086174411151986736767985236141210024246169504952388530992454332180039042895743325529308568400541) (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539338164624 : Int) * 17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 ≤ (8761535324224771956794108344457295179524109279908672237608965075444169261274490131866888102739386529880127347600408060070804256984439956096899555767031349029552406181530979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3909962542901843652894289501093270505491935848985586301215056302260889753779070227489385751042664131922044170436935613262613646161429228498099898429676049352651268060872704 rfl
  have hInt115 : (8761535324224771956794108344457295179524109279908672237608965075444169261274490131866888102739386529880127347600408060070804256984439956096899555767031349029552406181530979 : Int) * 1099511627776 < ((539338164624 : Int)+1) * 17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13951577021737220696053597692931384555973719139465835015132994581395758699097645837581361092614770412210948173200346407688863953564755097958233640783635950647348731939127295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) + ((q11EdgeS002G027082P07LogK : Rat) * L2.lo))) = N3.frac (539338164624) 1099511627776 := root129_rdn_cert (539338164624 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539338164626 : Int)-1) * 17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 < (8761535324252844591672701928436286475486410777833622989107319942028239383713086174411151986736767985236141210024246169504952388530992454332180039042895743325529308568400541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16914611449586522962236877117114511758771967925124795328809254492392598646857685788067560607471905052244212356242287988970049702147856500611371385026217520837863071669026815 rfl
  have hInt119 : (8761535324252844591672701928436286475486410777833622989107319942028239383713086174411151986736767985236141210024246169504952388530992454332180039042895743325529308568400541 : Int) * 1099511627776 ≤ (539338164626 : Int) * 17861539564639064348947887194024655061465654988451421316348050883656648452876716065070746843657434544132992343637282020951477599726184326456333539213312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946928115052541386711010076910143302693687063326625987538796391264049806019030277003186236185529491888779987394994031981427897578327825844962154187094479162136928330973184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) + ((q11EdgeS002G027082P07LogUp - q11EdgeS002G027082P07LogDown) / q11EdgeS002G027082P07LogDown)) + ((q11EdgeS002G027082P07LogK : Rat) * L2.hi))) = N3.frac (539338164626) 1099511627776 := root129_rup_cert (539338164626 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082P07LogPositive.lo = N3.frac (33708635289) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G027082P07LogPositive.hi = N3.frac (269669082313) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539338164624 : Int) * 68719476736 = (33708635289 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) + ((q11EdgeS002G027082P07LogK : Rat) * L2.lo))) = q11EdgeS002G027082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539338164626 : Int) * 549755813888 = (269669082313 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082P07LogY * q11EdgeS002G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P07LogY) * q11EdgeS002G027082P07LogP6) / ((1 : Rat) - (q11EdgeS002G027082P07LogY ^ 2))))) + ((q11EdgeS002G027082P07LogUp - q11EdgeS002G027082P07LogDown) / q11EdgeS002G027082P07LogDown)) + ((q11EdgeS002G027082P07LogK : Rat) * L2.hi))) = q11EdgeS002G027082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082P07LogValue : QI := ⟨((33708635289 : Rat) / 68719476736), ((269669082313 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082P07LogValue_exact : logI q11EdgeS002G027082P07LogArgument = q11EdgeS002G027082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P07LogArgument q11EdgeS002G027082P07LogK q11EdgeS002G027082P07LogPositive q11EdgeS002G027082P07LogValue q11EdgeS002G027082P07LogK_exact q11EdgeS002G027082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P07LogArgument = N3.frac (646701705781070370555637512583953618843289) (395978510325973902952765349723940281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395978510325973902952765349723940281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395978510325973902952765349723940281640624 rfl
  have hInt7 : (0 : Int) * 395978510325973902952765349723940281640625 < (646701705781070370555637512583953618843289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646701705781070370555637512583953618843288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P07LogPositive.lo = N3.frac (33708635289) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G027082P07LogPositive.hi = N3.frac (269669082313) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G027082P07LogValue.lo = N3.frac (33708635289) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G027082P07LogValue.hi = N3.frac (269669082313) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33708635289 : Int) * 68719476736 = (33708635289 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G027082P07LogPositive.lo = q11EdgeS002G027082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269669082313 : Int) * 549755813888 = (269669082313 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G027082P07LogPositive.hi = q11EdgeS002G027082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P07AtanMagnitude : Rat := ((18498422046480124081 : Rat) / 2750623481250000000)
def q11EdgeS002G027082P07AtanReduced : Rat := ((2750623481250000000 : Rat) / 18498422046480124081)
def q11EdgeS002G027082P07AtanRatio : Rat := ((-7495928121480124081 : Rat) / 76744311667170496324)
def q11EdgeS002G027082P07AtanDown : Rat := ((-107393759245 : Rat) / 1099511627776)
def q11EdgeS002G027082P07AtanUp : Rat := ((-26848439811 : Rat) / 274877906944)
def q11EdgeS002G027082P07AtanIndex : Nat := 1
theorem q11EdgeS002G027082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P07AtanArgument = q11EdgeS002G027082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P07AtanArgument = N3.frac (18498422046480124081) (2750623481250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2750623481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750623481249999999 rfl
  have hInt5 : (0 : Int) * 2750623481250000000 ≤ (18498422046480124081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18498422046480124081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P07AtanMagnitude = N3.frac (18498422046480124081) (2750623481250000000) := rfl
  have hInt8 : (2750623481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2750623481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18498422046480124081 : Int) * 2750623481250000000 = (18498422046480124081 : Int) * 2750623481250000000 := rfl
  have hBridge11 : q11EdgeS002G027082P07AtanArgument = q11EdgeS002G027082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P07AtanMagnitude = q11EdgeS002G027082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P07AtanMagnitude = N3.frac (18498422046480124081) (2750623481250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2750623481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750623481249999999 rfl
  have hInt5 : (1 : Int) * 2750623481250000000 < (18498422046480124081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15747798565230124080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2750623481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2750623481250000000 * (18498422046480124081 : Int) = (2750623481250000000 : Int) * 1 * (18498422046480124081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P07AtanMagnitude) = N3.frac (2750623481250000000) (18498422046480124081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P07AtanReduced = N3.frac (2750623481250000000) (18498422046480124081) := rfl
  have hInt14 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2750623481250000000 : Int) * 18498422046480124081 = (2750623481250000000 : Int) * 18498422046480124081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P07AtanMagnitude) = q11EdgeS002G027082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P07AtanIndex_exact : atIdx q11EdgeS002G027082P07AtanReduced = q11EdgeS002G027082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P07AtanReduced = N3.frac (2750623481250000000) (18498422046480124081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (18498422046480124081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18498422046480124080 rfl
  have hInt12 : (1 : Int) * 18498422046480124081 ≤ (2750623481250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3506565803519875919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G027082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (18498422046480124081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18498422046480124080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2750623481250000000 : Int) * 8 < (3 : Int) * 18498422046480124081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33490278289440372242 rfl
  have hBridge25 : q11EdgeS002G027082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G027082P07AtanIndex]
theorem q11EdgeS002G027082P07AtanRatio_exact : (q11EdgeS002G027082P07AtanReduced - (q11EdgeS002G027082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P07AtanReduced * ((q11EdgeS002G027082P07AtanIndex : Rat) / 4)) = q11EdgeS002G027082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P07AtanReduced = N3.frac (2750623481250000000) (18498422046480124081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G027082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G027082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G027082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73993688185920496324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2750623481250000000 : Int) * 4 - (1 : Int) * 18498422046480124081) * (73993688185920496324 : Int) = (-7495928121480124081 : Int) * 18498422046480124081 * 4 := rfl
  have hBridge16 : (q11EdgeS002G027082P07AtanReduced - ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7495928121480124081) (73993688185920496324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2750623481250000000 : Int) * (1 : Int) * (18498422046480124081 : Int) = (687655870312500000 : Int) * 18498422046480124081 * 4 := rfl
  have hBridge22 : (q11EdgeS002G027082P07AtanReduced * ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (687655870312500000) (18498422046480124081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 18498422046480124081 + (687655870312500000 : Int) * 1) * (18498422046480124081 : Int) = (19186077916792624081 : Int) * 1 * 18498422046480124081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P07AtanReduced * ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19186077916792624081) (18498422046480124081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (73993688185920496324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18498422046480124081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76744311667170496324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19186077916792624081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7495928121480124081 : Int) * 18498422046480124081 * (76744311667170496324 : Int) = (-7495928121480124081 : Int) * 73993688185920496324 * (19186077916792624081 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P07AtanReduced - ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P07AtanReduced * ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7495928121480124081) (76744311667170496324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P07AtanRatio = N3.frac (-7495928121480124081) (76744311667170496324) := rfl
  have hInt35 : (76744311667170496324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (76744311667170496324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7495928121480124081 : Int) * 76744311667170496324 = (-7495928121480124081 : Int) * 76744311667170496324 := rfl
  have hBridge38 : ((q11EdgeS002G027082P07AtanReduced - ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P07AtanReduced * ((q11EdgeS002G027082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P07AtanDown_exact : rdn q11EdgeS002G027082P07AtanRatio = q11EdgeS002G027082P07AtanDown := by
  have hBridge1 : q11EdgeS002G027082P07AtanRatio = N3.frac (-7495928121480124081) (76744311667170496324) := rfl
  have hInt2 : 0 < (76744311667170496324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-107393759245 : Int) * 76744311667170496324 ≤ (-7495928121480124081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66847753856047441524 rfl
  have hInt4 : (-7495928121480124081 : Int) * 1099511627776 < ((-107393759245 : Int)+1) * 76744311667170496324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9896557811123054799 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P07AtanRatio) = N3.frac (-107393759245) 1099511627776 := root129_rdn_cert (-107393759245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107393759245 : Int) * 1099511627776 = (-107393759245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P07AtanRatio) = q11EdgeS002G027082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P07AtanUp_exact : rup q11EdgeS002G027082P07AtanRatio = q11EdgeS002G027082P07AtanUp := by
  have hBridge1 : q11EdgeS002G027082P07AtanRatio = N3.frac (-7495928121480124081) (76744311667170496324) := rfl
  have hInt2 : 0 < (76744311667170496324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-107393759244 : Int)-1) * 76744311667170496324 < (-7495928121480124081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66847753856047441523 rfl
  have hInt4 : (-7495928121480124081 : Int) * 1099511627776 ≤ (-107393759244 : Int) * 76744311667170496324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9896557811123054800 rfl
  have hBridge5 : (rup q11EdgeS002G027082P07AtanRatio) = N3.frac (-107393759244) 1099511627776 := root129_rup_cert (-107393759244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P07AtanUp = N3.frac (-26848439811) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107393759244 : Int) * 274877906944 = (-26848439811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P07AtanRatio) = q11EdgeS002G027082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P07AtanH0 : Rat := ((1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G027082P07AtanH1 : Rat := ((490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G027082P07AtanH2 : Rat := ((1216142669671236110540985124836098015035882177675358039972378301552872204893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G027082P07AtanH3 : Rat := ((143623427594813446368440226275373070559152638465199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G027082P07AtanH4 : Rat := ((13194383240037963715037711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P07AtanP1 : Rat := ((11533419524773022970025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082P07AtanP2 : Rat := ((133019765934415583006571168048386272048500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082P07AtanP3 : Rat := ((1534172765608726123112482783203124770154049522228572093985568765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082P07AtanP4 : Rat := ((17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082P07AtanP5 : Rat := ((204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082P07AtanP6 : Rat := ((2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082P07AtanH6_exact : hsum (-q11EdgeS002G027082P07AtanDown ^ 2) 6 0 = q11EdgeS002G027082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge8 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (-11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P07AtanH5_exact : hsum (-q11EdgeS002G027082P07AtanDown ^ 2) 5 1 = q11EdgeS002G027082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge8 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (-11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11533419524773022970025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH6)) = q11EdgeS002G027082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P07AtanDown ^ 2) 5 0 q11EdgeS002G027082P07AtanH6 q11EdgeS002G027082P07AtanH5 q11EdgeS002G027082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_389ca5c41212aa91 : q11EdgeS002G027082P07AtanH4 = N3.frac (13194383240037963715037711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanH4_exact : hsum (-q11EdgeS002G027082P07AtanDown ^ 2) 4 2 = q11EdgeS002G027082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge8 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (-11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P07AtanH4 = N3.frac (13194383240037963715037711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_389ca5c41212aa91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11533419524773022970025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11533419524773022970025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH5) = N3.frac (-11533419524773022970025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11533419524773022970025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194383240037963715037711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH5)) = N3.frac (13194383240037963715037711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194383240037963715037711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194383240037963715037711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH5)) = q11EdgeS002G027082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P07AtanDown ^ 2) 4 1 q11EdgeS002G027082P07AtanH5 q11EdgeS002G027082P07AtanH4 q11EdgeS002G027082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa2d1658fe8f9337 : q11EdgeS002G027082P07AtanH3 = N3.frac (143623427594813446368440226275373070559152638465199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanH3_exact : hsum (-q11EdgeS002G027082P07AtanDown ^ 2) 3 3 = q11EdgeS002G027082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge8 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (-11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P07AtanH3 = N3.frac (143623427594813446368440226275373070559152638465199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa2d1658fe8f9337
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P07AtanH4 = N3.frac (13194383240037963715037711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_389ca5c41212aa91
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11533419524773022970025 : Int) * (13194383240037963715037711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-152176357277991790532081737648421198112097612775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH4) = N3.frac (-152176357277991790532081737648421198112097612775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-152176357277991790532081737648421198112097612775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143623427594813446368440226275373070559152638465199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH4)) = N3.frac (143623427594813446368440226275373070559152638465199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143623427594813446368440226275373070559152638465199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143623427594813446368440226275373070559152638465199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH4)) = q11EdgeS002G027082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P07AtanDown ^ 2) 3 2 q11EdgeS002G027082P07AtanH4 q11EdgeS002G027082P07AtanH3 q11EdgeS002G027082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b9fdd5fbd05fb1fb : q11EdgeS002G027082P07AtanH2 = N3.frac (1216142669671236110540985124836098015035882177675358039972378301552872204893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanH2_exact : hsum (-q11EdgeS002G027082P07AtanDown ^ 2) 2 4 = q11EdgeS002G027082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge8 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (-11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P07AtanH2 = N3.frac (1216142669671236110540985124836098015035882177675358039972378301552872204893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9fdd5fbd05fb1fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P07AtanH3 = N3.frac (143623427594813446368440226275373070559152638465199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa2d1658fe8f9337
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11533419524773022970025 : Int) * (143623427594813446368440226275373070559152638465199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1656469244036845972048008635748903286512832571889179601178959188582659975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH3) = N3.frac (-1656469244036845972048008635748903286512832571889179601178959188582659975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1656469244036845972048008635748903286512832571889179601178959188582659975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216142669671236110540985124836098015035882177675358039972378301552872204893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH3)) = N3.frac (1216142669671236110540985124836098015035882177675358039972378301552872204893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216142669671236110540985124836098015035882177675358039972378301552872204893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216142669671236110540985124836098015035882177675358039972378301552872204893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH3)) = q11EdgeS002G027082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P07AtanDown ^ 2) 2 3 q11EdgeS002G027082P07AtanH3 q11EdgeS002G027082P07AtanH2 q11EdgeS002G027082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eab539f5523fce8d : q11EdgeS002G027082P07AtanH1 = N3.frac (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanH1_exact : hsum (-q11EdgeS002G027082P07AtanDown ^ 2) 1 5 = q11EdgeS002G027082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge8 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (-11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P07AtanH1 = N3.frac (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eab539f5523fce8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P07AtanH2 = N3.frac (1216142669671236110540985124836098015035882177675358039972378301552872204893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9fdd5fbd05fb1fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11533419524773022970025 : Int) * (1216142669671236110540985124836098015035882177675358039972378301552872204893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2805256722259164687402122293892330335456526989495931219968074069231713269963824174465531439466465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH2) = N3.frac (-2805256722259164687402122293892330335456526989495931219968074069231713269963824174465531439466465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2805256722259164687402122293892330335456526989495931219968074069231713269963824174465531439466465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH2)) = N3.frac (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH2)) = q11EdgeS002G027082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P07AtanDown ^ 2) 1 4 q11EdgeS002G027082P07AtanH2 q11EdgeS002G027082P07AtanH1 q11EdgeS002G027082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b6588b7f110a9fb3 : q11EdgeS002G027082P07AtanH0 = N3.frac (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanH0_exact : hsum (-q11EdgeS002G027082P07AtanDown ^ 2) 0 6 = q11EdgeS002G027082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge8 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (-11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P07AtanH0 = N3.frac (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6588b7f110a9fb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P07AtanH1 = N3.frac (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eab539f5523fce8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11533419524773022970025 : Int) * (490607748575471064345847891831274208137768217674890858637798537337701043385364142880838710642882591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5658384986425272219944551469005133287054072168073105725584404526321197646116320378314686361169493066443259361622187334775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH1) = N3.frac (-5658384986425272219944551469005133287054072168073105725584404526321197646116320378314686361169493066443259361622187334775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5658384986425272219944551469005133287054072168073105725584404526321197646116320378314686361169493066443259361622187334775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH1)) = N3.frac (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P07AtanDown ^ 2)) * q11EdgeS002G027082P07AtanH1)) = q11EdgeS002G027082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P07AtanDown ^ 2) 0 5 q11EdgeS002G027082P07AtanH1 q11EdgeS002G027082P07AtanH0 q11EdgeS002G027082P07AtanH1_exact hBridge33
theorem q11EdgeS002G027082P07AtanP0_exact : (q11EdgeS002G027082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_195206ff990fcc6e : q11EdgeS002G027082P07AtanP1 = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanP1_exact : (q11EdgeS002G027082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P07AtanP1 = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195206ff990fcc6e
  have hBridge2 : q11EdgeS002G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge10 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11533419524773022970025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07AtanP0 * (q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11533419524773022970025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11533419524773022970025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P07AtanP0 * (q11EdgeS002G027082P07AtanDown ^ 2)) = q11EdgeS002G027082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07AtanDown ^ 2) 0 q11EdgeS002G027082P07AtanP0 q11EdgeS002G027082P07AtanP1 q11EdgeS002G027082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b0814c71b2cd0ee : q11EdgeS002G027082P07AtanP2 = N3.frac (133019765934415583006571168048386272048500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanP2_exact : (q11EdgeS002G027082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P07AtanP2 = N3.frac (133019765934415583006571168048386272048500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b0814c71b2cd0ee
  have hBridge2 : q11EdgeS002G027082P07AtanP1 = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195206ff990fcc6e
  have hBridge3 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge10 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11533419524773022970025 : Int) * (11533419524773022970025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (133019765934415583006571168048386272048500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07AtanP1 * (q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (133019765934415583006571168048386272048500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133019765934415583006571168048386272048500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (133019765934415583006571168048386272048500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P07AtanP1 * (q11EdgeS002G027082P07AtanDown ^ 2)) = q11EdgeS002G027082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07AtanDown ^ 2) 1 q11EdgeS002G027082P07AtanP1 q11EdgeS002G027082P07AtanP2 q11EdgeS002G027082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af27cccbbb7d9a83 : q11EdgeS002G027082P07AtanP3 = N3.frac (1534172765608726123112482783203124770154049522228572093985568765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanP3_exact : (q11EdgeS002G027082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P07AtanP3 = N3.frac (1534172765608726123112482783203124770154049522228572093985568765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af27cccbbb7d9a83
  have hBridge2 : q11EdgeS002G027082P07AtanP2 = N3.frac (133019765934415583006571168048386272048500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b0814c71b2cd0ee
  have hBridge3 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge10 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133019765934415583006571168048386272048500625 : Int) * (11533419524773022970025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1534172765608726123112482783203124770154049522228572093985568765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07AtanP2 * (q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (1534172765608726123112482783203124770154049522228572093985568765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1534172765608726123112482783203124770154049522228572093985568765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1534172765608726123112482783203124770154049522228572093985568765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P07AtanP2 * (q11EdgeS002G027082P07AtanDown ^ 2)) = q11EdgeS002G027082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07AtanDown ^ 2) 2 q11EdgeS002G027082P07AtanP2 q11EdgeS002G027082P07AtanP3 q11EdgeS002G027082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4d4d12e84c254fb : q11EdgeS002G027082P07AtanP4 = N3.frac (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanP4_exact : (q11EdgeS002G027082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P07AtanP4 = N3.frac (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4d4d12e84c254fb
  have hBridge2 : q11EdgeS002G027082P07AtanP3 = N3.frac (1534172765608726123112482783203124770154049522228572093985568765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af27cccbbb7d9a83
  have hBridge3 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge10 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1534172765608726123112482783203124770154049522228572093985568765625 : Int) * (11533419524773022970025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07AtanP3 * (q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P07AtanP3 * (q11EdgeS002G027082P07AtanDown ^ 2)) = q11EdgeS002G027082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07AtanDown ^ 2) 3 q11EdgeS002G027082P07AtanP3 q11EdgeS002G027082P07AtanP4 q11EdgeS002G027082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f55a5817bfbc194 : q11EdgeS002G027082P07AtanP5 = N3.frac (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanP5_exact : (q11EdgeS002G027082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P07AtanP5 = N3.frac (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f55a5817bfbc194
  have hBridge2 : q11EdgeS002G027082P07AtanP4 = N3.frac (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4d4d12e84c254fb
  have hBridge3 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge10 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17694258129246708400876662224653993720126084940019014217868784832711512869192310625390625 : Int) * (11533419524773022970025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07AtanP4 * (q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P07AtanP4 * (q11EdgeS002G027082P07AtanDown ^ 2)) = q11EdgeS002G027082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07AtanDown ^ 2) 4 q11EdgeS002G027082P07AtanP4 q11EdgeS002G027082P07AtanP5 q11EdgeS002G027082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7710862c9194a62d : q11EdgeS002G027082P07AtanP6 = N3.frac (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanP6_exact : (q11EdgeS002G027082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P07AtanP6 = N3.frac (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7710862c9194a62d
  have hBridge2 : q11EdgeS002G027082P07AtanP5 = N3.frac (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f55a5817bfbc194
  have hBridge3 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107393759245 : Int) * (-107393759245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11533419524773022970025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P07AtanDown ^ 2) = (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanDown) := pow_two q11EdgeS002G027082P07AtanDown
  have hBridge10 : (q11EdgeS002G027082P07AtanDown ^ 2) = N3.frac (11533419524773022970025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204075302184227770054865005661778441062886333792407232309410355010419666862240179929706933784094326113291015625 : Int) * (11533419524773022970025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P07AtanP5 * (q11EdgeS002G027082P07AtanDown ^ 2)) = N3.frac (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P07AtanP5 * (q11EdgeS002G027082P07AtanDown ^ 2)) = q11EdgeS002G027082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P07AtanDown ^ 2) 5 q11EdgeS002G027082P07AtanP5 q11EdgeS002G027082P07AtanP6 q11EdgeS002G027082P07AtanP5_exact hBridge19
def q11EdgeS002G027082P07AtanSeries : QI := ⟨((-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705 : Rat) / (9009 * 2 ^ 520)), ((-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G027082P07AtanShifted : QI := ⟨((2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G027082P07AtanPositive : QI := ⟨((20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G027082P07AtanValue : QI := ⟨((1564806118373 : Rat) / 1099511627776), ((1564806118375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d79fef9fb2f18eab : q11EdgeS002G027082P07AtanSeries.lo = N3.frac (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a89d4ae9b8534dc6 : q11EdgeS002G027082P07AtanSeries.hi = N3.frac (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanSeries_exact : atser q11EdgeS002G027082P07AtanRatio = q11EdgeS002G027082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P07AtanRatio q11EdgeS002G027082P07AtanDown q11EdgeS002G027082P07AtanUp q11EdgeS002G027082P07AtanH0 q11EdgeS002G027082P07AtanP6 q11EdgeS002G027082P07AtanSeries
    q11EdgeS002G027082P07AtanDown_exact q11EdgeS002G027082P07AtanUp_exact q11EdgeS002G027082P07AtanH0_exact q11EdgeS002G027082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P07AtanDown = N3.frac (-107393759245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P07AtanUp = N3.frac (-26848439811) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G027082P07AtanH0 = N3.frac (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6588b7f110a9fb3
  have hBridge7 : q11EdgeS002G027082P07AtanP6 = N3.frac (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7710862c9194a62d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-107393759245 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107393759244 rfl
  have hBridge11 : q11EdgeS002G027082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-107393759245 : Int) * (1783840780527802380411607434729082095623432042262578788666062529556347604411554627500029543461966024118637638815491825574793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-191573367315415692870862072848747094377222928927366051502846854001290091289706997561903829020941643008566833900346196092044853182711285 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanH0) = N3.frac (-191573367315415692870862072848747094377222928927366051502846854001290091289706997561903829020941643008566833900346196092044853182711285) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G027082P07AtanDown) = N3.frac (107393759245) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-107393759245) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (107393759245 : Int) * (2353686074735527304216963728002820516594082965088077347623347157919055941609180960278074874117801151134270243580011198025586181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (252771195648456296357200475850032571240051473344224718890599917618614088990863157929741481283090818593697677207799229495163821741112120361328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G027082P07AtanDown) * q11EdgeS002G027082P07AtanP6) = N3.frac (252771195648456296357200475850032571240051473344224718890599917618614088990863157929741481283090818593697677207799229495163821741112120361328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (252771195648456296357200475850032571240051473344224718890599917618614088990863157929741481283090818593697677207799229495163821741112120361328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (252771195648456296357200475850032571240051473344224718890599917618614088990863157929741481283090818593697677207799229495163821741112120361328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G027082P07AtanDown) * q11EdgeS002G027082P07AtanP6) / (13 : Rat)) = N3.frac (252771195648456296357200475850032571240051473344224718890599917618614088990863157929741481283090818593697677207799229495163821741112120361328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-191573367315415692870862072848747094377222928927366051502846854001290091289706997561903829020941643008566833900346196092044853182711285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (252771195648456296357200475850032571240051473344224718890599917618614088990863157929741481283090818593697677207799229495163821741112120361328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanH0) - (((-q11EdgeS002G027082P07AtanDown) * q11EdgeS002G027082P07AtanP6) / (13 : Rat))) = N3.frac (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-191573367315415692870862072848747094377222928927366051502846854001290091289706997561903829020941643008566833900346196092044853182711285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (252771195648456296357200475850032571240051473344224718890599917618614088990863157929741481283090818593697677207799229495163821741112120361328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3010773871275428099776929491469270913402797676520485200977778788493510773976026426599451093471676869297952164416743749516498753964915419544490471775967486759455 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanH0) + (((-q11EdgeS002G027082P07AtanDown) * q11EdgeS002G027082P07AtanP6) / (13 : Rat))) = N3.frac (-3010773871275428099776929491469270913402797676520485200977778788493510773976026426599451093471676869297952164416743749516498753964915419544490471775967486759455) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26848439811 : Int) * 1099511627776 - (-107393759245 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G027082P07AtanUp - q11EdgeS002G027082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3010773871275428099776929491469270913402797676520485200977778788493510773976026426599451093471676869297952164416743749516498753964915419544490471775967486759455 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanH0) + (((-q11EdgeS002G027082P07AtanDown) * q11EdgeS002G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P07AtanUp - q11EdgeS002G027082P07AtanDown)) = N3.frac (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G027082P07AtanSeries.lo = N3.frac (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d79fef9fb2f18eab
  have hBridge53 : q11EdgeS002G027082P07AtanSeries.hi = N3.frac (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a89d4ae9b8534dc6
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanH0) - (((-q11EdgeS002G027082P07AtanDown) * q11EdgeS002G027082P07AtanP6) / (13 : Rat))) = q11EdgeS002G027082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G027082P07AtanDown * q11EdgeS002G027082P07AtanH0) + (((-q11EdgeS002G027082P07AtanDown) * q11EdgeS002G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P07AtanUp - q11EdgeS002G027082P07AtanDown)) = q11EdgeS002G027082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_af454ff30b10f035 : q11EdgeS002G027082P07AtanShifted.lo = N3.frac (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0500415d0a81d53 : q11EdgeS002G027082P07AtanShifted.hi = N3.frac (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanShifted_exact : atanS q11EdgeS002G027082P07AtanReduced = q11EdgeS002G027082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P07AtanReduced q11EdgeS002G027082P07AtanRatio q11EdgeS002G027082P07AtanIndex q11EdgeS002G027082P07AtanSeries q11EdgeS002G027082P07AtanShifted
    q11EdgeS002G027082P07AtanIndex_exact q11EdgeS002G027082P07AtanRatio_exact q11EdgeS002G027082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G027082P07AtanSeries.lo = N3.frac (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d79fef9fb2f18eab
  have hBridge9 : q11EdgeS002G027082P07AtanSeries.hi = N3.frac (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a89d4ae9b8534dc6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3010773871275778440654098251896021993262325821664223912319833883953893145461845825726792429808567490991010528291314614497108763696995716601423653174788287540705 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G027082P07AtanSeries.lo) = N3.frac (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3010773871247304267087132717456754103959591041271996080310510063395420628926761452604423825000013031615453165248564868694026001699250328731595763613643118563871 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G027082P07AtanSeries.hi) = N3.frac (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G027082P07AtanShifted.lo = N3.frac (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af454ff30b10f035
  have hBridge21 : q11EdgeS002G027082P07AtanShifted.hi = N3.frac (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0500415d0a81d53
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G027082P07AtanSeries.lo) = q11EdgeS002G027082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G027082P07AtanSeries.hi) = q11EdgeS002G027082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G027082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d442d1cabb193143 : q11EdgeS002G027082P07AtanPositive.lo = N3.frac (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a95203a5cc39c03 : q11EdgeS002G027082P07AtanPositive.hi = N3.frac (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P07AtanPositive_exact : atanP q11EdgeS002G027082P07AtanMagnitude = q11EdgeS002G027082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P07AtanMagnitude q11EdgeS002G027082P07AtanReduced q11EdgeS002G027082P07AtanShifted q11EdgeS002G027082P07AtanPositive
    q11EdgeS002G027082P07AtanReduced_exact q11EdgeS002G027082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P07AtanMagnitude = N3.frac (18498422046480124081) (2750623481250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2750623481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750623481249999999 rfl
  have hInt7 : (1 : Int) * 2750623481250000000 < (18498422046480124081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15747798565230124080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P07AtanShifted.lo = N3.frac (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af454ff30b10f035
  have hBridge24 : q11EdgeS002G027082P07AtanShifted.hi = N3.frac (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0500415d0a81d53
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2176558589654714050731005342885239000538967940080655098997368503453868731995029225541604542443846393248398117231278390302475522397318989175075019357369387708746160393573160533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P07AtanShifted.hi) = N3.frac (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2176558589641136506695660982266941160313268169777333211264050096787368852649936883915355628036219314834849884749575209088680230273967301305104544374614386535277818842329065899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P07AtanShifted.lo) = N3.frac (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P07AtanPositive.lo = N3.frac (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d442d1cabb193143
  have hBridge46 : q11EdgeS002G027082P07AtanPositive.hi = N3.frac (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a95203a5cc39c03
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P07AtanShifted.hi) = q11EdgeS002G027082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P07AtanShifted.lo) = q11EdgeS002G027082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P07AtanValue_exact : atanI q11EdgeS002G027082P07AtanArgument = q11EdgeS002G027082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P07AtanArgument q11EdgeS002G027082P07AtanMagnitude q11EdgeS002G027082P07AtanPositive q11EdgeS002G027082P07AtanValue
    q11EdgeS002G027082P07AtanMagnitude_exact q11EdgeS002G027082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P07AtanArgument = N3.frac (18498422046480124081) (2750623481250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2750623481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750623481249999999 rfl
  have hInt7 : (0 : Int) * 2750623481250000000 ≤ (18498422046480124081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18498422046480124081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P07AtanPositive.lo = N3.frac (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d442d1cabb193143
  have hBridge10 : q11EdgeS002G027082P07AtanPositive.hi = N3.frac (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a95203a5cc39c03
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1564806118373 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10615485641068687279534934296821742624129024058775610330174129274360602734185491291979081232402272232817291939310120351518831474784057497064435248473444777672957197164899991552 rfl
  have hInt13 : (20984814388805782879241963284980159456390464873851271458890413823218748422189672427067001405256040958238278708766574704107753693062413106232028752621245556434738759338572851627 : Int) * 1099511627776 < ((1564806118373 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4129502352199483773939478692538177757030840037625375014053356693228431951719365240492608898479763043068877129342473988342187657326883255944283104052899414327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P07AtanPositive.lo) = N3.frac (1564806118373) 1099511627776 := root129_rdn_cert (1564806118373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1564806118375 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10799165272363742596266441849886430749329935137238875967496589509211063334109151177329207324984320826996169248042366088844437541831394459192450056988622374813317128443444330495 rfl
  have hInt17 : (20984814388819360423351032585564798151883536709101392948529531550367253228255902198531195493093192319314185391902688061700979830529027765801304323264555261373250692652448667221 : Int) * 1099511627776 ≤ (1564806118375 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3945822720904428457207971139473489631829928959162109376730896458377971351795705355142482805897714448889999820610228251016581590279546293816268295537721817186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G027082P07AtanPositive.hi) = N3.frac (1564806118375) 1099511627776 := root129_rup_cert (1564806118375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P07AtanValue.lo = N3.frac (1564806118373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082P07AtanValue.hi = N3.frac (1564806118375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1564806118373 : Int) * 1099511627776 = (1564806118373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P07AtanPositive.lo) = q11EdgeS002G027082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564806118375 : Int) * 1099511627776 = (1564806118375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P07AtanPositive.hi) = q11EdgeS002G027082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P07 : EV := ⟨⟨((-377425029027 : Rat) / 549755813888), ((-754850058051 : Rat) / 1099511627776)⟩, ⟨((33708635289 : Rat) / 137438953472), ((269669082313 : Rat) / 1099511627776)⟩, ⟨((1564806118373 : Rat) / 1099511627776), ((1564806118375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082P07AtU_exact : edge q11EdgeS002G027082P07U q11EdgeS002G027082Y = q11EdgeS002G027082P07 := by
  refine q11Edge082_exact q11EdgeS002G027082P07U q11EdgeS002G027082Y q11EdgeS002G027082P07LogArgument q11EdgeS002G027082P07AtanArgument q11EdgeS002G027082P07LogValue q11EdgeS002G027082P07AtanValue q11EdgeS002G027082P07
    q11EdgeS002G027082P07LogArgument_exact q11EdgeS002G027082P07AtanArgument_exact q11EdgeS002G027082P07LogValue_exact q11EdgeS002G027082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P07U = N3.frac (795432147998645335483) (629268234003571725625) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (629268234003571725625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629268234003571725624 rfl
  have hInt18 : (0 : Int) * 629268234003571725625 ≤ (795432147998645335483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795432147998645335483 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P07LogValue.lo = N3.frac (33708635289) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G027082P07LogValue.hi = N3.frac (269669082313) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (33708635289 : Int) * (137438953472 : Int) = (33708635289 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.lo) = N3.frac (33708635289) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (269669082313 : Int) * (1099511627776 : Int) = (269669082313 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.hi) = N3.frac (269669082313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P07AtanValue.lo = N3.frac (1564806118373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082P07AtanValue.hi = N3.frac (1564806118375) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((33708635289 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103730318183 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.lo) - (1 : Rat)) = N3.frac (-103730318183) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86485967534624502679989125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (795432147998645335483 : Int) * (-103730318183 : Int) * (86485967534624502679989125120000 : Int) = (-82510429804886627302620369987389 : Int) * 629268234003571725625 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82510429804886627302620369987389) (86485967534624502679989125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1564806118373 : Int) * (8648596753462450267998912512 : Int) = (2313503443380236954728359375 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.lo) = N3.frac (2313503443380236954728359375) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86485967534624502679989125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86485967534624502679989125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82510429804886627302620369987389 : Int) * 8648596753462450267998912512 + (2313503443380236954728359375 : Int) * 86485967534624502679989125120000) * (86485967534624502679989125120000 : Int) = (-59375395371084257755336776237389 : Int) * 86485967534624502679989125120000 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.lo)) = N3.frac (-59375395371084257755336776237389) (86485967534624502679989125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((269669082313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829842545463 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.hi) - (1 : Rat)) = N3.frac (-829842545463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (629268234003571725625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691887740276996021439913000960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (795432147998645335483 : Int) * (-829842545463 : Int) * (691887740276996021439913000960000 : Int) = (-660083438438297586272964314563629 : Int) * 629268234003571725625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.hi) - (1 : Rat))) = N3.frac (-660083438438297586272964314563629) (691887740276996021439913000960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1564806118375 : Int) * (8648596753462450267998912512 : Int) = (2313503443383193874970703125 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.hi) = N3.frac (2313503443383193874970703125) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691887740276996021439913000960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691887740276996021439913000960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-660083438438297586272964314563629 : Int) * 8648596753462450267998912512 + (2313503443383193874970703125 : Int) * 691887740276996021439913000960000) * (691887740276996021439913000960000 : Int) = (-475003162967642076275308064563629 : Int) * 691887740276996021439913000960000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.hi)) = N3.frac (-475003162967642076275308064563629) (691887740276996021439913000960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86485967534624502679989125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-754850058054 : Int) * 86485967534624502679989125120000 ≤ (-59375395371084257755336776237389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63237296461578889072813734363136 rfl
  have hInt80 : (-59375395371084257755336776237389 : Int) * 1099511627776 < ((-754850058054 : Int)+1) * 86485967534624502679989125120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23248671073045613607175390756863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.lo))) = N3.frac (-754850058054) 1099511627776 := root129_rdn_cert (-754850058054 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691887740276996021439913000960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-754850058051 : Int)-1) * 691887740276996021439913000960000 < (-475003162967642076275308064563629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256803242079044220269706814160895 rfl
  have hInt84 : (-475003162967642076275308064563629 : Int) * 1099511627776 ≤ (-754850058051 : Int) * 691887740276996021439913000960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435084498197951801170206186799104 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.hi))) = N3.frac (-754850058051) 1099511627776 := root129_rup_cert (-754850058051 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P07.g.lo = N3.frac (-377425029027) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-754850058054 : Int) * 549755813888 = (-377425029027 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.lo))) = q11EdgeS002G027082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P07.g.hi = N3.frac (-754850058051) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-754850058051 : Int) * 1099511627776 = (-754850058051 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P07AtanValue.hi))) = q11EdgeS002G027082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P07.l.lo = N3.frac (33708635289) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33708635289 : Int) * 137438953472 = (33708635289 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.lo) = q11EdgeS002G027082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P07.l.hi = N3.frac (269669082313) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (269669082313 : Int) * 1099511627776 = (269669082313 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P07LogValue.hi) = q11EdgeS002G027082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P07.a.lo = N3.frac (1564806118373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1564806118373 : Int) * 1099511627776 = (1564806118373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082P07AtanValue.lo = q11EdgeS002G027082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P07.a.hi = N3.frac (1564806118375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1564806118375 : Int) * 1099511627776 = (1564806118375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082P07AtanValue.hi = q11EdgeS002G027082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P07_exact : edge (q11EdgeS002G027082X - pinnedEdge 7) q11EdgeS002G027082Y = q11EdgeS002G027082P07 := by
  rw [q11EdgeS002G027082P07U_exact]
  exact q11EdgeS002G027082P07AtU_exact

end Li2Lean.P0.Q11Data
end
