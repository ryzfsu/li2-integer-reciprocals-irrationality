/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G026.Coordinates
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
def q11EdgeS000G026082P03U : Rat := ((89053983227931886311 : Rat) / 50020661470676101250)
def q11EdgeS000G026082P03LogArgument : Rat := ((7936029469679400837604648223290629188721 : Rat) / 2502066573963980624391844787900251562500)
def q11EdgeS000G026082P03AtanArgument : Rat := ((29684661075977295437 : Rat) / 775853717500000000)
theorem q11EdgeS000G026082P03U_exact : q11EdgeS000G026082X - pinnedEdge 3 = q11EdgeS000G026082P03U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (20 : Int) * 200082645882704405000) * (50020661470676101250 : Int) = (89053983227931886311 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 3) = N3.frac (89053983227931886311) (50020661470676101250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P03U = N3.frac (89053983227931886311) (50020661470676101250) := rfl
  have hInt9 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89053983227931886311 : Int) * 50020661470676101250 = (89053983227931886311 : Int) * 50020661470676101250 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 3) = q11EdgeS000G026082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P03LogArgument_exact : q11EdgeS000G026082P03U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P03LogArgument := by
  have hBridge1 : q11EdgeS000G026082P03U = N3.frac (89053983227931886311) (50020661470676101250) := rfl
  have hInt2 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89053983227931886311 : Int) * (89053983227931886311 : Int) * (2502066573963980624391844787900251562500 : Int) = (7930611928760773709348398223290629188721 : Int) * 50020661470676101250 * 50020661470676101250 := rfl
  have hBridge6 : (q11EdgeS000G026082P03U * q11EdgeS000G026082P03U) = N3.frac (7930611928760773709348398223290629188721) (2502066573963980624391844787900251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03U ^ 2) = (q11EdgeS000G026082P03U * q11EdgeS000G026082P03U) := pow_two q11EdgeS000G026082P03U
  have hBridge8 : (q11EdgeS000G026082P03U ^ 2) = N3.frac (7930611928760773709348398223290629188721) (2502066573963980624391844787900251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt10 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862048922000000 : Int) * (1862048922000000 : Int) * (1601322607336947599610780664256161 : Int) = (3467226187921362084000000000000 : Int) * 40016529176540881 * 40016529176540881 := rfl
  have hBridge14 : (q11EdgeS000G026082Y * q11EdgeS000G026082Y) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G026082Y ^ 2) = (q11EdgeS000G026082Y * q11EdgeS000G026082Y) := pow_two q11EdgeS000G026082Y
  have hBridge16 : (q11EdgeS000G026082Y ^ 2) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := hBridge15.trans hBridge14
  have hInt17 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7930611928760773709348398223290629188721 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 2502066573963980624391844787900251562500) * (2502066573963980624391844787900251562500 : Int) = (7936029469679400837604648223290629188721 : Int) * 2502066573963980624391844787900251562500 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P03U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (7936029469679400837604648223290629188721) (2502066573963980624391844787900251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P03LogArgument = N3.frac (7936029469679400837604648223290629188721) (2502066573963980624391844787900251562500) := rfl
  have hInt23 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7936029469679400837604648223290629188721 : Int) * 2502066573963980624391844787900251562500 = (7936029469679400837604648223290629188721 : Int) * 2502066573963980624391844787900251562500 := rfl
  have hBridge26 : ((q11EdgeS000G026082P03U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P03AtanArgument_exact : q11EdgeS000G026082P03U / q11EdgeS000G026082Y = q11EdgeS000G026082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P03U = N3.frac (89053983227931886311) (50020661470676101250) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (775853717500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89053983227931886311 : Int) * 40016529176540881 * (775853717500000000 : Int) = (29684661075977295437 : Int) * 50020661470676101250 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P03U / q11EdgeS000G026082Y) = N3.frac (29684661075977295437) (775853717500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P03AtanArgument = N3.frac (29684661075977295437) (775853717500000000) := rfl
  have hInt10 : (775853717500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (775853717500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29684661075977295437 : Int) * 775853717500000000 = (29684661075977295437 : Int) * 775853717500000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P03U / q11EdgeS000G026082Y) = q11EdgeS000G026082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P03LogK : Int := 2
def q11EdgeS000G026082P03LogDown : Rat := ((435927483459 : Rat) / 549755813888)
def q11EdgeS000G026082P03LogUp : Rat := ((871854966919 : Rat) / 1099511627776)
def q11EdgeS000G026082P03LogY : Rat := ((-113828330429 : Rat) / 985683297347)
theorem q11EdgeS000G026082P03LogK_exact : logRed q11EdgeS000G026082P03LogArgument = q11EdgeS000G026082P03LogK := by
  have hBridge1 : q11EdgeS000G026082P03LogArgument = N3.frac (7936029469679400837604648223290629188721) (2502066573963980624391844787900251562500) := rfl
  have hInt2 : (2502066573963980624391844787900251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-267037093735980881311291945308185375819 : Int) * 7936029469679400837604648223290629188721 + (846985554836316955528406997644531237575 : Int) * 2502066573963980624391844787900251562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P03LogArgument.num = (7936029469679400837604648223290629188721 : Int) ∧ q11EdgeS000G026082P03LogArgument.den = (2502066573963980624391844787900251562500 : Nat) := N3.canonical hInt2 (-267037093735980881311291945308185375819) (846985554836316955528406997644531237575) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7936029469679400837604648223290629188721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7936029469679400837604648223290629188721 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7936029469679400837604648223290629188721 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2502066573963980624391844787900251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2502066573963980624391844787900251562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2502066573963980624391844787900251562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7936029469679400837604648223290629188721 : Int) * 1 * (10008266295855922497567379151601006250000 : Int) = (7936029469679400837604648223290629188721 : Int) * 2502066573963980624391844787900251562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P03LogArgument / pow2z (2 : Int)) = N3.frac (7936029469679400837604648223290629188721) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10008266295855922497567379151601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10008266295855922497567379151601006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7936029469679400837604648223290629188721 : Int) * 3 ≤ (4 : Int) * 10008266295855922497567379151601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16224976774385487477455571936532137433837 rfl
  have hBridge42 : (q11EdgeS000G026082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10008266295855922497567379151601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10008266295855922497567379151601006249999 rfl
  have hInt45 : (2 : Int) * 10008266295855922497567379151601006250000 ≤ (7936029469679400837604648223290629188721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3791555817326357517679186366669875066163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7936029469679400837604648223290629188721 : Int) - (Nat.log2 2502066573963980624391844787900251562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G026082P03LogDown_exact : rdn (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK) = q11EdgeS000G026082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogArgument = N3.frac (7936029469679400837604648223290629188721) (2502066573963980624391844787900251562500) := rfl
  have hInt10 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7936029469679400837604648223290629188721 : Int) * 1 * (10008266295855922497567379151601006250000 : Int) = (7936029469679400837604648223290629188721 : Int) * 2502066573963980624391844787900251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK) = N3.frac (7936029469679400837604648223290629188721) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10008266295855922497567379151601006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871854966918 : Int) * 10008266295855922497567379151601006250000 ≤ (7936029469679400837604648223290629188721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5504342200085315039087803588583772014496 rfl
  have hInt18 : (7936029469679400837604648223290629188721 : Int) * 1099511627776 < ((871854966918 : Int)+1) * 10008266295855922497567379151601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4503924095770607458479575563017234235503 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK)) = N3.frac (871854966918) 1099511627776 := root129_rdn_cert (871854966918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P03LogDown = N3.frac (435927483459) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871854966918 : Int) * 549755813888 = (435927483459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK)) = q11EdgeS000G026082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P03LogUp_exact : rup (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK) = q11EdgeS000G026082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogArgument = N3.frac (7936029469679400837604648223290629188721) (2502066573963980624391844787900251562500) := rfl
  have hInt10 : (2502066573963980624391844787900251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10008266295855922497567379151601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7936029469679400837604648223290629188721 : Int) * 1 * (10008266295855922497567379151601006250000 : Int) = (7936029469679400837604648223290629188721 : Int) * 2502066573963980624391844787900251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK) = N3.frac (7936029469679400837604648223290629188721) (10008266295855922497567379151601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10008266295855922497567379151601006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871854966919 : Int)-1) * 10008266295855922497567379151601006250000 < (7936029469679400837604648223290629188721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5504342200085315039087803588583772014495 rfl
  have hInt18 : (7936029469679400837604648223290629188721 : Int) * 1099511627776 ≤ (871854966919 : Int) * 10008266295855922497567379151601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4503924095770607458479575563017234235504 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK)) = N3.frac (871854966919) 1099511627776 := root129_rup_cert (871854966919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P03LogUp = N3.frac (871854966919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871854966919 : Int) * 1099511627776 = (871854966919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P03LogArgument / pow2z q11EdgeS000G026082P03LogK)) = q11EdgeS000G026082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P03LogY_exact : logCoordinate q11EdgeS000G026082P03LogDown = q11EdgeS000G026082P03LogY := by
  have hBridge1 : q11EdgeS000G026082P03LogDown = N3.frac (435927483459) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435927483459 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113828330429 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P03LogDown - (1 : Rat)) = N3.frac (-113828330429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435927483459 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985683297347 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P03LogDown + (1 : Rat)) = N3.frac (985683297347) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113828330429 : Int) * 549755813888 * (985683297347 : Int) = (-113828330429 : Int) * 549755813888 * (985683297347 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P03LogDown - (1 : Rat)) / (q11EdgeS000G026082P03LogDown + (1 : Rat))) = N3.frac (-113828330429) (985683297347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P03LogDown = ((q11EdgeS000G026082P03LogDown - (1 : Rat)) / (q11EdgeS000G026082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P03LogDown = N3.frac (-113828330429) (985683297347) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt23 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113828330429 : Int) * 985683297347 = (-113828330429 : Int) * 985683297347 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P03LogDown = q11EdgeS000G026082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P03LogH0 : Rat := ((39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836 : Rat) / 38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205)
def q11EdgeS000G026082P03LogH1 : Rat := ((13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991 : Rat) / 40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245)
def q11EdgeS000G026082P03LogH2 : Rat := ((8333496358130871411716224795367575883199416577206039667268572199100359136 : Rat) / 41270230843725228947273181917919399686426328980078655885098824570172336805)
def q11EdgeS000G026082P03LogH3 : Rat := ((1226377575073661627523581697153623420597867072155 : Rat) / 8495561712481197356350869736581429430157503661529)
def q11EdgeS000G026082P03LogH4 : Rat := ((982172653511971005048988 : Rat) / 8744144064019689755145681)
def q11EdgeS000G026082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P03LogP1 : Rat := ((12956888808253607324041 : Rat) / 971571562668854417238409)
def q11EdgeS000G026082P03LogP2 : Rat := ((167880967589447584661051641141063236776569681 : Rat) / 943951301386799706261207748509047714461944851281)
def q11EdgeS000G026082P03LogP3 : Rat := ((2175215030078499991545186134865994706517286167661498063405783000921 : Rat) / 917116240971671754383848487064875548587251755112859019668862768226051929)
def q11EdgeS000G026082P03LogP4 : Rat := ((28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761 : Rat) / 891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961)
def q11EdgeS000G026082P03LogP5 : Rat := ((365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201 : Rat) / 865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049)
def q11EdgeS000G026082P03LogP6 : Rat := ((4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241 : Rat) / 841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041)
theorem q11EdgeS000G026082P03LogH6_exact : hsum (q11EdgeS000G026082P03LogY ^ 2) 6 0 = q11EdgeS000G026082P03LogH6 := by
  have hBridge1 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt2 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge6 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge8 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P03LogH5_exact : hsum (q11EdgeS000G026082P03LogY ^ 2) 5 1 = q11EdgeS000G026082P03LogH5 := by
  have hBridge1 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt2 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge6 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge8 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12956888808253607324041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971571562668854417238409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH6)) = q11EdgeS000G026082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 5 0 q11EdgeS000G026082P03LogH6 q11EdgeS000G026082P03LogH5 q11EdgeS000G026082P03LogH6_exact hBridge32
theorem q11EdgeS000G026082P03LogH4_exact : hsum (q11EdgeS000G026082P03LogY ^ 2) 4 2 = q11EdgeS000G026082P03LogH4 := by
  have hBridge1 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt2 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge6 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge8 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogH4 = N3.frac (982172653511971005048988) (8744144064019689755145681) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12956888808253607324041 : Int) * (1 : Int) * (971571562668854417238409 : Int) = (1177898982568509756731 : Int) * 971571562668854417238409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH5) = N3.frac (1177898982568509756731) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8744144064019689755145681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 971571562668854417238409 + (1177898982568509756731 : Int) * 9) * (8744144064019689755145681 : Int) = (982172653511971005048988 : Int) * 9 * 971571562668854417238409 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH5)) = N3.frac (982172653511971005048988) (8744144064019689755145681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8744144064019689755145681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8744144064019689755145681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (982172653511971005048988 : Int) * 8744144064019689755145681 = (982172653511971005048988 : Int) * 8744144064019689755145681 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH5)) = q11EdgeS000G026082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 4 1 q11EdgeS000G026082P03LogH5 q11EdgeS000G026082P03LogH4 q11EdgeS000G026082P03LogH5_exact hBridge32
theorem q11EdgeS000G026082P03LogH3_exact : hsum (q11EdgeS000G026082P03LogY ^ 2) 3 3 = q11EdgeS000G026082P03LogH3 := by
  have hBridge1 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt2 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge6 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge8 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogH3 = N3.frac (1226377575073661627523581697153623420597867072155) (8495561712481197356350869736581429430157503661529) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P03LogH4 = N3.frac (982172653511971005048988) (8744144064019689755145681) := rfl
  have hInt19 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8744144064019689755145681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8495561712481197356350869736581429430157503661529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12956888808253607324041 : Int) * (982172653511971005048988 : Int) * (8495561712481197356350869736581429430157503661529 : Int) = (12725901862062005187743163356276359146795120508 : Int) * 971571562668854417238409 * 8744144064019689755145681 := rfl
  have hBridge23 : ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH4) = N3.frac (12725901862062005187743163356276359146795120508) (8495561712481197356350869736581429430157503661529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8495561712481197356350869736581429430157503661529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8495561712481197356350869736581429430157503661529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8495561712481197356350869736581429430157503661529 + (12725901862062005187743163356276359146795120508 : Int) * 7) * (8495561712481197356350869736581429430157503661529 : Int) = (1226377575073661627523581697153623420597867072155 : Int) * 7 * 8495561712481197356350869736581429430157503661529 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH4)) = N3.frac (1226377575073661627523581697153623420597867072155) (8495561712481197356350869736581429430157503661529) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8495561712481197356350869736581429430157503661529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8495561712481197356350869736581429430157503661529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1226377575073661627523581697153623420597867072155 : Int) * 8495561712481197356350869736581429430157503661529 = (1226377575073661627523581697153623420597867072155 : Int) * 8495561712481197356350869736581429430157503661529 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH4)) = q11EdgeS000G026082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 3 2 q11EdgeS000G026082P03LogH4 q11EdgeS000G026082P03LogH3 q11EdgeS000G026082P03LogH4_exact hBridge32
theorem q11EdgeS000G026082P03LogH2_exact : hsum (q11EdgeS000G026082P03LogY ^ 2) 2 4 = q11EdgeS000G026082P03LogH2 := by
  have hBridge1 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt2 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge6 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge8 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogH2 = N3.frac (8333496358130871411716224795367575883199416577206039667268572199100359136) (41270230843725228947273181917919399686426328980078655885098824570172336805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P03LogH3 = N3.frac (1226377575073661627523581697153623420597867072155) (8495561712481197356350869736581429430157503661529) := rfl
  have hInt19 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8495561712481197356350869736581429430157503661529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8254046168745045789454636383583879937285265796015731177019764914034467361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12956888808253607324041 : Int) * (1226377575073661627523581697153623420597867072155 : Int) * (8254046168745045789454636383583879937285265796015731177019764914034467361 : Int) = (15890037877165124452317682356739189182830156238061698049761457013178355 : Int) * 971571562668854417238409 * 8495561712481197356350869736581429430157503661529 := rfl
  have hBridge23 : ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH3) = N3.frac (15890037877165124452317682356739189182830156238061698049761457013178355) (8254046168745045789454636383583879937285265796015731177019764914034467361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8254046168745045789454636383583879937285265796015731177019764914034467361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41270230843725228947273181917919399686426328980078655885098824570172336805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8254046168745045789454636383583879937285265796015731177019764914034467361 + (15890037877165124452317682356739189182830156238061698049761457013178355 : Int) * 5) * (41270230843725228947273181917919399686426328980078655885098824570172336805 : Int) = (8333496358130871411716224795367575883199416577206039667268572199100359136 : Int) * 5 * 8254046168745045789454636383583879937285265796015731177019764914034467361 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH3)) = N3.frac (8333496358130871411716224795367575883199416577206039667268572199100359136) (41270230843725228947273181917919399686426328980078655885098824570172336805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41270230843725228947273181917919399686426328980078655885098824570172336805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41270230843725228947273181917919399686426328980078655885098824570172336805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8333496358130871411716224795367575883199416577206039667268572199100359136 : Int) * 41270230843725228947273181917919399686426328980078655885098824570172336805 = (8333496358130871411716224795367575883199416577206039667268572199100359136 : Int) * 41270230843725228947273181917919399686426328980078655885098824570172336805 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH3)) = q11EdgeS000G026082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 2 3 q11EdgeS000G026082P03LogH3 q11EdgeS000G026082P03LogH2 q11EdgeS000G026082P03LogH3_exact hBridge32
theorem q11EdgeS000G026082P03LogH1_exact : hsum (q11EdgeS000G026082P03LogY ^ 2) 1 5 = q11EdgeS000G026082P03LogH1 := by
  have hBridge1 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt2 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge6 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge8 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogH1 = N3.frac (13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991) (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P03LogH2 = N3.frac (8333496358130871411716224795367575883199416577206039667268572199100359136) (41270230843725228947273181917919399686426328980078655885098824570172336805) := rfl
  have hInt19 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41270230843725228947273181917919399686426328980078655885098824570172336805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12956888808253607324041 : Int) * (8333496358130871411716224795367575883199416577206039667268572199100359136 : Int) * (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) = (107976185696288083305044102414307053952733219614045814482553846252982671569091598636083026788576 : Int) * 971571562668854417238409 * 41270230843725228947273181917919399686426328980078655885098824570172336805 := rfl
  have hBridge23 : ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH2) = N3.frac (107976185696288083305044102414307053952733219614045814482553846252982671569091598636083026788576) (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 + (107976185696288083305044102414307053952733219614045814482553846252982671569091598636083026788576 : Int) * 3) * (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) = (13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991 : Int) * 3 * 40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH2)) = N3.frac (13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991) (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991 : Int) * 40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 = (13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991 : Int) * 40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH2)) = q11EdgeS000G026082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 1 4 q11EdgeS000G026082P03LogH2 q11EdgeS000G026082P03LogH1 q11EdgeS000G026082P03LogH2_exact hBridge32
theorem q11EdgeS000G026082P03LogH0_exact : hsum (q11EdgeS000G026082P03LogY ^ 2) 0 6 = q11EdgeS000G026082P03LogH0 := by
  have hBridge1 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt2 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge6 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge8 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P03LogH0 = N3.frac (39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836) (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P03LogH1 = N3.frac (13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991) (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245) := rfl
  have hInt19 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12956888808253607324041 : Int) * (13473637076543779679099801294962548014945704087355645089285182570916076486569877932031461136902991 : Int) * (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) = (174576417443540951290227917167124519456202888352523568660482244028308115409431372559210491325923837607577983101719106631 : Int) * 971571562668854417238409 * 40096982672542474787384271577644722882978912603224797824407886173989281445002359000186134330343245 := rfl
  have hBridge23 : ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH1) = N3.frac (174576417443540951290227917167124519456202888352523568660482244028308115409431372559210491325923837607577983101719106631) (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 + (174576417443540951290227917167124519456202888352523568660482244028308115409431372559210491325923837607577983101719106631 : Int) * 1) * (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) = (39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836 : Int) * 1 * 38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH1)) = N3.frac (39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836) (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836 : Int) * 38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 = (39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836 : Int) * 38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P03LogY ^ 2) * q11EdgeS000G026082P03LogH1)) = q11EdgeS000G026082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 0 5 q11EdgeS000G026082P03LogH1 q11EdgeS000G026082P03LogH0 q11EdgeS000G026082P03LogH1_exact hBridge32
theorem q11EdgeS000G026082P03LogP0_exact : (q11EdgeS000G026082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P03LogP0 := by
  have hBridge1 : q11EdgeS000G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P03LogP1_exact : (q11EdgeS000G026082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P03LogP1 := by
  have hBridge1 : q11EdgeS000G026082P03LogP1 = N3.frac (12956888808253607324041) (971571562668854417238409) := rfl
  have hBridge2 : q11EdgeS000G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt4 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge8 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge10 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12956888808253607324041 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 1 * 971571562668854417238409 := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogP0 * (q11EdgeS000G026082P03LogY ^ 2)) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12956888808253607324041 : Int) * 971571562668854417238409 = (12956888808253607324041 : Int) * 971571562668854417238409 := rfl
  have hBridge19 : (q11EdgeS000G026082P03LogP0 * (q11EdgeS000G026082P03LogY ^ 2)) = q11EdgeS000G026082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 0 q11EdgeS000G026082P03LogP0 q11EdgeS000G026082P03LogP1 q11EdgeS000G026082P03LogP0_exact hBridge19
theorem q11EdgeS000G026082P03LogP2_exact : (q11EdgeS000G026082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P03LogP2 := by
  have hBridge1 : q11EdgeS000G026082P03LogP2 = N3.frac (167880967589447584661051641141063236776569681) (943951301386799706261207748509047714461944851281) := rfl
  have hBridge2 : q11EdgeS000G026082P03LogP1 = N3.frac (12956888808253607324041) (971571562668854417238409) := rfl
  have hBridge3 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt4 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge8 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge10 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge9.trans hBridge8
  have hInt11 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (943951301386799706261207748509047714461944851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12956888808253607324041 : Int) * (12956888808253607324041 : Int) * (943951301386799706261207748509047714461944851281 : Int) = (167880967589447584661051641141063236776569681 : Int) * 971571562668854417238409 * 971571562668854417238409 := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogP1 * (q11EdgeS000G026082P03LogY ^ 2)) = N3.frac (167880967589447584661051641141063236776569681) (943951301386799706261207748509047714461944851281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943951301386799706261207748509047714461944851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943951301386799706261207748509047714461944851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167880967589447584661051641141063236776569681 : Int) * 943951301386799706261207748509047714461944851281 = (167880967589447584661051641141063236776569681 : Int) * 943951301386799706261207748509047714461944851281 := rfl
  have hBridge19 : (q11EdgeS000G026082P03LogP1 * (q11EdgeS000G026082P03LogY ^ 2)) = q11EdgeS000G026082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 1 q11EdgeS000G026082P03LogP1 q11EdgeS000G026082P03LogP2 q11EdgeS000G026082P03LogP1_exact hBridge19
theorem q11EdgeS000G026082P03LogP3_exact : (q11EdgeS000G026082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P03LogP3 := by
  have hBridge1 : q11EdgeS000G026082P03LogP3 = N3.frac (2175215030078499991545186134865994706517286167661498063405783000921) (917116240971671754383848487064875548587251755112859019668862768226051929) := rfl
  have hBridge2 : q11EdgeS000G026082P03LogP2 = N3.frac (167880967589447584661051641141063236776569681) (943951301386799706261207748509047714461944851281) := rfl
  have hBridge3 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt4 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge8 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge10 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge9.trans hBridge8
  have hInt11 : (943951301386799706261207748509047714461944851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917116240971671754383848487064875548587251755112859019668862768226051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167880967589447584661051641141063236776569681 : Int) * (12956888808253607324041 : Int) * (917116240971671754383848487064875548587251755112859019668862768226051929 : Int) = (2175215030078499991545186134865994706517286167661498063405783000921 : Int) * 943951301386799706261207748509047714461944851281 * 971571562668854417238409 := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogP2 * (q11EdgeS000G026082P03LogY ^ 2)) = N3.frac (2175215030078499991545186134865994706517286167661498063405783000921) (917116240971671754383848487064875548587251755112859019668862768226051929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917116240971671754383848487064875548587251755112859019668862768226051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917116240971671754383848487064875548587251755112859019668862768226051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2175215030078499991545186134865994706517286167661498063405783000921 : Int) * 917116240971671754383848487064875548587251755112859019668862768226051929 = (2175215030078499991545186134865994706517286167661498063405783000921 : Int) * 917116240971671754383848487064875548587251755112859019668862768226051929 := rfl
  have hBridge19 : (q11EdgeS000G026082P03LogP2 * (q11EdgeS000G026082P03LogY ^ 2)) = q11EdgeS000G026082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 2 q11EdgeS000G026082P03LogP2 q11EdgeS000G026082P03LogP3 q11EdgeS000G026082P03LogP2_exact hBridge19
theorem q11EdgeS000G026082P03LogP4_exact : (q11EdgeS000G026082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P03LogP4 := by
  have hBridge1 : q11EdgeS000G026082P03LogP4 = N3.frac (28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761) (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961) := rfl
  have hBridge2 : q11EdgeS000G026082P03LogP3 = N3.frac (2175215030078499991545186134865994706517286167661498063405783000921) (917116240971671754383848487064875548587251755112859019668862768226051929) := rfl
  have hBridge3 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt4 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge8 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge10 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge9.trans hBridge8
  have hInt11 : (917116240971671754383848487064875548587251755112859019668862768226051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2175215030078499991545186134865994706517286167661498063405783000921 : Int) * (12956888808253607324041 : Int) * (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 : Int) = (28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761 : Int) * 917116240971671754383848487064875548587251755112859019668862768226051929 * 971571562668854417238409 := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogP3 * (q11EdgeS000G026082P03LogY ^ 2)) = N3.frac (28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761) (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761 : Int) * 891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 = (28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761 : Int) * 891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 := rfl
  have hBridge19 : (q11EdgeS000G026082P03LogP3 * (q11EdgeS000G026082P03LogY ^ 2)) = q11EdgeS000G026082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 3 q11EdgeS000G026082P03LogP3 q11EdgeS000G026082P03LogP4 q11EdgeS000G026082P03LogP3_exact hBridge19
theorem q11EdgeS000G026082P03LogP5_exact : (q11EdgeS000G026082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P03LogP5 := by
  have hBridge1 : q11EdgeS000G026082P03LogP5 = N3.frac (365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201) (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049) := rfl
  have hBridge2 : q11EdgeS000G026082P03LogP4 = N3.frac (28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761) (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961) := rfl
  have hBridge3 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt4 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge8 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge10 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge9.trans hBridge8
  have hInt11 : (891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28184019278769150364871888566145001173059690451953995877946120721675602965755901448441761 : Int) * (12956888808253607324041 : Int) * (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 : Int) = (365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201 : Int) * 891044059389832773052983812836549397399531391182773284986841914977539587666719088893025207340961 * 971571562668854417238409 := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogP4 * (q11EdgeS000G026082P03LogY ^ 2)) = N3.frac (365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201) (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201 : Int) * 865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 = (365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201 : Int) * 865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 := rfl
  have hBridge19 : (q11EdgeS000G026082P03LogP4 * (q11EdgeS000G026082P03LogY ^ 2)) = q11EdgeS000G026082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 4 q11EdgeS000G026082P03LogP4 q11EdgeS000G026082P03LogP5 q11EdgeS000G026082P03LogP4_exact hBridge19
theorem q11EdgeS000G026082P03LogP6_exact : (q11EdgeS000G026082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P03LogP6 := by
  have hBridge1 : q11EdgeS000G026082P03LogP6 = N3.frac (4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241) (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041) := rfl
  have hBridge2 : q11EdgeS000G026082P03LogP5 = N3.frac (365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201) (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049) := rfl
  have hBridge3 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hInt4 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge8 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge10 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge9.trans hBridge8
  have hInt11 : (865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (365177203964687910088286288344725651831409952507555664957722076379938563197055136151086559665853918936443676201 : Int) * (12956888808253607324041 : Int) * (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 : Int) = (4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241 : Int) * 865713069188179349310811890101239388557637633123393857993914794195342129920084003722137373661981727037321836531688171049 * 971571562668854417238409 := rfl
  have hBridge15 : (q11EdgeS000G026082P03LogP5 * (q11EdgeS000G026082P03LogY ^ 2)) = N3.frac (4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241) (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241 : Int) * 841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 = (4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241 : Int) * 841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 := rfl
  have hBridge19 : (q11EdgeS000G026082P03LogP5 * (q11EdgeS000G026082P03LogY ^ 2)) = q11EdgeS000G026082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03LogY ^ 2) 5 q11EdgeS000G026082P03LogP5 q11EdgeS000G026082P03LogP6 q11EdgeS000G026082P03LogP5_exact hBridge19
def q11EdgeS000G026082P03LogPositive : QI := ⟨((1269161943605 : Rat) / 1099511627776), ((1269161943611 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P03LogPositive_exact : logPos q11EdgeS000G026082P03LogArgument q11EdgeS000G026082P03LogK = q11EdgeS000G026082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P03LogArgument q11EdgeS000G026082P03LogK q11EdgeS000G026082P03LogDown q11EdgeS000G026082P03LogUp q11EdgeS000G026082P03LogY q11EdgeS000G026082P03LogH0 q11EdgeS000G026082P03LogP6 q11EdgeS000G026082P03LogPositive
    q11EdgeS000G026082P03LogDown_exact q11EdgeS000G026082P03LogUp_exact q11EdgeS000G026082P03LogY_exact q11EdgeS000G026082P03LogH0_exact q11EdgeS000G026082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P03LogDown = N3.frac (435927483459) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G026082P03LogUp = N3.frac (871854966919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082P03LogY = N3.frac (-113828330429) (985683297347) := rfl
  have hBridge7 : q11EdgeS000G026082P03LogH0 = N3.frac (39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836) (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205) := rfl
  have hBridge8 : q11EdgeS000G026082P03LogP6 = N3.frac (4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241) (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435927483459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435927483458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985683297347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985683297346 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113828330429 : Int) * 1 < (0 : Int) * 985683297347 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113828330428 rfl
  have hBridge16 : q11EdgeS000G026082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082P03LogY) = N3.frac (113828330429) (985683297347) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113828330429) (985683297347))
  have hInt18 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113828330429 : Int) * (39131664530911611670276762971722897004549896378905247178386647982818703961813211540055392306115101554287060627027686803836 : Int) * (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 : Int) = (-4454292040461386217797195973425785903659039921435737061103315273709993749366805641159101164383694097028279018572463461638567112725644 : Int) * 985683297347 * 38957088113468070718986535054555772485093693490552723609726165738790395846403780167496181814789177716679482643925967697205 := rfl
  have hBridge22 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0) = N3.frac (-4454292040461386217797195973425785903659039921435737061103315273709993749366805641159101164383694097028279018572463461638567112725644) (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4454292040461386217797195973425785903659039921435737061103315273709993749366805641159101164383694097028279018572463461638567112725644 : Int) * (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 : Int) = (-8908584080922772435594391946851571807318079842871474122206630547419987498733611282318202328767388194056558037144926923277134225451288 : Int) * 1 * 38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) = N3.frac (-8908584080922772435594391946851571807318079842871474122206630547419987498733611282318202328767388194056558037144926923277134225451288) (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (829060389363642139877477204664496277386925030953056125845409585415906640091069184073501108161039771217345307318558690615537759898108992239560078384255678227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113828330429 : Int) * (4731560427079409622934085858088831737691518316402212859655203054645525376405230823583317160824538844701964426993797275882452286848241 : Int) * (829060389363642139877477204664496277386925030953056125845409585415906640091069184073501108161039771217345307318558690615537759898108992239560078384255678227 : Int) = (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389 : Int) * 985683297347 * 841102199454009492733583280640640579917042816361980280738999301516492961800534727260084186860062576851095401235381374619012563936458418604621041 := rfl
  have hBridge32 : ((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) = N3.frac (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389) (829060389363642139877477204664496277386925030953056125845409585415906640091069184073501108161039771217345307318558690615537759898108992239560078384255678227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985683297347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113828330429 : Int) * (-113828330429 : Int) * (971571562668854417238409 : Int) = (12956888808253607324041 : Int) * 985683297347 * 985683297347 := rfl
  have hBridge37 : (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) = N3.frac (12956888808253607324041) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082P03LogY ^ 2) = (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogY) := pow_two q11EdgeS000G026082P03LogY
  have hBridge39 : (q11EdgeS000G026082P03LogY ^ 2) = N3.frac (12956888808253607324041) (971571562668854417238409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971571562668854417238409 - (12956888808253607324041 : Int) * 1) * (971571562668854417238409 : Int) = (958614673860600809914368 : Int) * 1 * 971571562668854417238409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2)) = N3.frac (958614673860600809914368) (971571562668854417238409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (829060389363642139877477204664496277386925030953056125845409585415906640091069184073501108161039771217345307318558690615537759898108992239560078384255678227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971571562668854417238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (818004031095184444113135534072971122228944278872215238634352752273169544962591914340747232801434633827195766114885331904291392945758765788546423431945519104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958614673860600809914368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389 : Int) * 971571562668854417238409 * (818004031095184444113135534072971122228944278872215238634352752273169544962591914340747232801434633827195766114885331904291392945758765788546423431945519104 : Int) = (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389 : Int) * 829060389363642139877477204664496277386925030953056125845409585415906640091069184073501108161039771217345307318558690615537759898108992239560078384255678227 * (958614673860600809914368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))) = N3.frac (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389) (818004031095184444113135534072971122228944278872215238634352752273169544962591914340747232801434633827195766114885331904291392945758765788546423431945519104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (818004031095184444113135534072971122228944278872215238634352752273169544962591914340747232801434633827195766114885331904291392945758765788546423431945519104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389 : Int) * (409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 : Int) = (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389 : Int) * 1 * 818004031095184444113135534072971122228944278872215238634352752273169544962591914340747232801434633827195766114885331904291392945758765788546423431945519104 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2)))) = N3.frac (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389) (409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G026082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G026082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G026082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871854966919 : Int) * 549755813888 - (435927483459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G026082P03LogUp - q11EdgeS000G026082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871854966918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435927483459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871854966918 : Int) = (1 : Int) * 1099511627776 * (435927483459 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082P03LogUp - q11EdgeS000G026082P03LogDown) / q11EdgeS000G026082P03LogDown) = N3.frac (1) (871854966918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (227223341970884567809204315020269756174706744131170899620653542298102651378497753983540898000398509396443268365245925528969831373821879385707339842207088640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8908584080922772435594391946851571807318079842871474122206630547419987498733611282318202328767388194056558037144926923277134225451288 : Int) * 409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 - (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389 : Int) * 38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135) * (227223341970884567809204315020269756174706744131170899620653542298102651378497753983540898000398509396443268365245925528969831373821879385707339842207088640 : Int) = (-52715428539148126036849191457308167205309284137363994482443117531074838057274015114894963030438225395720357793884403234355567641636684054254163298930392537 : Int) * 38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 * 409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) = N3.frac (-52715428539148126036849191457308167205309284137363994482443117531074838057274015114894963030438225395720357793884403234355567641636684054254163298930392537) (227223341970884567809204315020269756174706744131170899620653542298102651378497753983540898000398509396443268365245925528969831373821879385707339842207088640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (227223341970884567809204315020269756174706744131170899620653542298102651378497753983540898000398509396443268365245925528969831373821879385707339842207088640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21669706532562691479607039930369353883238481915585603677811960439501061570977950476030435371436930598873450123333542397400839936620891512461408600064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52715428539148126036849191457308167205309284137363994482443117531074838057274015114894963030438225395720357793884403234355567641636684054254163298930392537 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 227223341970884567809204315020269756174706744131170899620653542298102651378497753983540898000398509396443268365245925528969831373821879385707339842207088640) * (21669706532562691479607039930369353883238481915585603677811960439501061570977950476030435371436930598873450123333542397400839936620891512461408600064000000000000000000000 : Int) = (25013256945601055486811812438696435684915049400496287552006273662184953458930971075198872524905797085303336054555555247074520233276247237634487097537353991256457405989751 : Int) * 227223341970884567809204315020269756174706744131170899620653542298102651378497753983540898000398509396443268365245925528969831373821879385707339842207088640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) + ((q11EdgeS000G026082P03LogK : Rat) * L2.lo)) = N3.frac (25013256945601055486811812438696435684915049400496287552006273662184953458930971075198872524905797085303336054555555247074520233276247237634487097537353991256457405989751) (21669706532562691479607039930369353883238481915585603677811960439501061570977950476030435371436930598873450123333542397400839936620891512461408600064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8908584080922772435594391946851571807318079842871474122206630547419987498733611282318202328767388194056558037144926923277134225451288 : Int) * 409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 + (538585623738375397981583421541591541472532400590136855855625456313281006011759214390857631594241741706281122821253603452587851470188267525425389 : Int) * 38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135) * (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 : Int) = (-474438856846947278094258969135957670632367641821550626336086689221117287952333325973937075130035452245540802727896817880987572740204277973585587015119278943 : Int) * 38399351066720827625893228910668936357419888206002958601186423405154337681178650987462960444234015141427409012407005341138832875815135 * 409002015547592222056567767036485561114472139436107619317176376136584772481295957170373616400717316913597883057442665952145696472879382894273211715972759552 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) = N3.frac (-474438856846947278094258969135957670632367641821550626336086689221117287952333325973937075130035452245540802727896817880987572740204277973585587015119278943) (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871854966918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-474438856846947278094258969135957670632367641821550626336086689221117287952333325973937075130035452245540802727896817880987572740204277973585587015119278943 : Int) * 871854966918 + (1 : Int) * 2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760) * (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 : Int) = (-474438856844601692927763841404540572094281742626695888035147897141880486596609282053251524470841830611843711502251313362355697238956439956202680218079990623 : Int) * 2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 * 871854966918 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) + ((q11EdgeS000G026082P03LogUp - q11EdgeS000G026082P03LogDown) / q11EdgeS000G026082P03LogDown)) = N3.frac (-474438856844601692927763841404540572094281742626695888035147897141880486596609282053251524470841830611843711502251313362355697238956439956202680218079990623) (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (195027358793064223316463359373324184949146337240270433100307643955509554138801554284273918342932375389861051110001881576607559429588023612152677400576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-474438856844601692927763841404540572094281742626695888035147897141880486596609282053251524470841830611843711502251313362355697238956439956202680218079990623 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760) * (195027358793064223316463359373324184949146337240270433100307643955509554138801554284273918342932375389861051110001881576607559429588023612152677400576000000000000000000000 : Int) = (225119312511146827091264283699167126846424193181579254853240262897118245157786254033609862959739785683446505204531061153798816861901933984955791596210661022678234996990161 : Int) * 2045010077737961110282838835182427805572360697180538096585881880682923862406479785851868082003586584567989415287213329760728482364396914471366058579863797760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) + ((q11EdgeS000G026082P03LogUp - q11EdgeS000G026082P03LogDown) / q11EdgeS000G026082P03LogDown)) + ((q11EdgeS000G026082P03LogK : Rat) * L2.hi)) = N3.frac (225119312511146827091264283699167126846424193181579254853240262897118245157786254033609862959739785683446505204531061153798816861901933984955791596210661022678234996990161) (195027358793064223316463359373324184949146337240270433100307643955509554138801554284273918342932375389861051110001881576607559429588023612152677400576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21669706532562691479607039930369353883238481915585603677811960439501061570977950476030435371436930598873450123333542397400839936620891512461408600064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269161943605 : Int) * 21669706532562691479607039930369353883238481915585603677811960439501061570977950476030435371436930598873450123333542397400839936620891512461408600064000000000000000000000 ≤ (25013256945601055486811812438696435684915049400496287552006273662184953458930971075198872524905797085303336054555555247074520233276247237634487097537353991256457405989751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19923661240107975387509171471233474904857763062320283760557594520843284954062911631861113778902770105502459159482289442538153724748979914877400499597953931001614382923776 rfl
  have hInt115 : (25013256945601055486811812438696435684915049400496287552006273662184953458930971075198872524905797085303336054555555247074520233276247237634487097537353991256457405989751 : Int) * 1099511627776 < ((1269161943605 : Int)+1) * 21669706532562691479607039930369353883238481915585603677811960439501061570977950476030435371436930598873450123333542397400839936620891512461408600064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1746045292454716092097868459135878978380718853265319917254365918657776616915038844169321592534160493370990963851252954862686211871911597584008100466046068998385617076223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) + ((q11EdgeS000G026082P03LogK : Rat) * L2.lo))) = N3.frac (1269161943605) 1099511627776 := root129_rdn_cert (1269161943605 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (195027358793064223316463359373324184949146337240270433100307643955509554138801554284273918342932375389861051110001881576607559429588023612152677400576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269161943611 : Int)-1) * 195027358793064223316463359373324184949146337240270433100307643955509554138801554284273918342932375389861051110001881576607559429588023612152677400576000000000000000000000 < (225119312511146827091264283699167126846424193181579254853240262897118245157786254033609862959739785683446505204531061153798816861901933984955791596210661022678234996990161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14876547775890586283876177703259827891540406436421954518285254260293781653817574445296853605464480644866927441636577978192645902971847567846520930543012627302381766311935 rfl
  have hInt119 : (225119312511146827091264283699167126846424193181579254853240262897118245157786254033609862959739785683446505204531061153798816861901933984955791596210661022678234996990161 : Int) * 1099511627776 ≤ (1269161943611 : Int) * 195027358793064223316463359373324184949146337240270433100307643955509554138801554284273918342932375389861051110001881576607559429588023612152677400576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180150811017173637032587181670064357057605930803848478582022389695215772484983979838977064737467894744994123668365303598414913526616176044306156470032987372697618233688064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) + ((q11EdgeS000G026082P03LogUp - q11EdgeS000G026082P03LogDown) / q11EdgeS000G026082P03LogDown)) + ((q11EdgeS000G026082P03LogK : Rat) * L2.hi))) = N3.frac (1269161943611) 1099511627776 := root129_rup_cert (1269161943611 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082P03LogPositive.lo = N3.frac (1269161943605) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G026082P03LogPositive.hi = N3.frac (1269161943611) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269161943605 : Int) * 1099511627776 = (1269161943605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) + ((q11EdgeS000G026082P03LogK : Rat) * L2.lo))) = q11EdgeS000G026082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269161943611 : Int) * 1099511627776 = (1269161943611 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082P03LogY * q11EdgeS000G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P03LogY) * q11EdgeS000G026082P03LogP6) / ((1 : Rat) - (q11EdgeS000G026082P03LogY ^ 2))))) + ((q11EdgeS000G026082P03LogUp - q11EdgeS000G026082P03LogDown) / q11EdgeS000G026082P03LogDown)) + ((q11EdgeS000G026082P03LogK : Rat) * L2.hi))) = q11EdgeS000G026082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082P03LogValue : QI := ⟨((1269161943605 : Rat) / 1099511627776), ((1269161943611 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082P03LogValue_exact : logI q11EdgeS000G026082P03LogArgument = q11EdgeS000G026082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P03LogArgument q11EdgeS000G026082P03LogK q11EdgeS000G026082P03LogPositive q11EdgeS000G026082P03LogValue q11EdgeS000G026082P03LogK_exact q11EdgeS000G026082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P03LogArgument = N3.frac (7936029469679400837604648223290629188721) (2502066573963980624391844787900251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2502066573963980624391844787900251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2502066573963980624391844787900251562499 rfl
  have hInt7 : (0 : Int) * 2502066573963980624391844787900251562500 < (7936029469679400837604648223290629188721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7936029469679400837604648223290629188720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P03LogPositive.lo = N3.frac (1269161943605) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082P03LogPositive.hi = N3.frac (1269161943611) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082P03LogValue.lo = N3.frac (1269161943605) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082P03LogValue.hi = N3.frac (1269161943611) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269161943605 : Int) * 1099511627776 = (1269161943605 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082P03LogPositive.lo = q11EdgeS000G026082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269161943611 : Int) * 1099511627776 = (1269161943611 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082P03LogPositive.hi = q11EdgeS000G026082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P03AtanMagnitude : Rat := ((29684661075977295437 : Rat) / 775853717500000000)
def q11EdgeS000G026082P03AtanReduced : Rat := ((775853717500000000 : Rat) / 29684661075977295437)
def q11EdgeS000G026082P03AtanRatio : Rat := ((775853717500000000 : Rat) / 29684661075977295437)
def q11EdgeS000G026082P03AtanDown : Rat := ((28737406893 : Rat) / 1099511627776)
def q11EdgeS000G026082P03AtanUp : Rat := ((14368703447 : Rat) / 549755813888)
def q11EdgeS000G026082P03AtanIndex : Nat := 0
theorem q11EdgeS000G026082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P03AtanArgument = q11EdgeS000G026082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P03AtanArgument = N3.frac (29684661075977295437) (775853717500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (775853717500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775853717499999999 rfl
  have hInt5 : (0 : Int) * 775853717500000000 ≤ (29684661075977295437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29684661075977295437 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P03AtanMagnitude = N3.frac (29684661075977295437) (775853717500000000) := rfl
  have hInt8 : (775853717500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (775853717500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29684661075977295437 : Int) * 775853717500000000 = (29684661075977295437 : Int) * 775853717500000000 := rfl
  have hBridge11 : q11EdgeS000G026082P03AtanArgument = q11EdgeS000G026082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P03AtanMagnitude = q11EdgeS000G026082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P03AtanMagnitude = N3.frac (29684661075977295437) (775853717500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (775853717500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775853717499999999 rfl
  have hInt5 : (1 : Int) * 775853717500000000 < (29684661075977295437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28908807358477295436 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (775853717500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 775853717500000000 * (29684661075977295437 : Int) = (775853717500000000 : Int) * 1 * (29684661075977295437 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P03AtanMagnitude) = N3.frac (775853717500000000) (29684661075977295437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P03AtanReduced = N3.frac (775853717500000000) (29684661075977295437) := rfl
  have hInt14 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (775853717500000000 : Int) * 29684661075977295437 = (775853717500000000 : Int) * 29684661075977295437 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P03AtanMagnitude) = q11EdgeS000G026082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P03AtanIndex_exact : atIdx q11EdgeS000G026082P03AtanReduced = q11EdgeS000G026082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P03AtanReduced = N3.frac (775853717500000000) (29684661075977295437) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29684661075977295437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29684661075977295436 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (775853717500000000 : Int) * 8 < (1 : Int) * 29684661075977295437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23477831335977295436 rfl
  have hBridge13 : q11EdgeS000G026082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P03AtanIndex]
theorem q11EdgeS000G026082P03AtanRatio_exact : (q11EdgeS000G026082P03AtanReduced - (q11EdgeS000G026082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P03AtanReduced * ((q11EdgeS000G026082P03AtanIndex : Rat) / 4)) = q11EdgeS000G026082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P03AtanReduced = N3.frac (775853717500000000) (29684661075977295437) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((775853717500000000 : Int) * 1 - (0 : Int) * 29684661075977295437) * (29684661075977295437 : Int) = (775853717500000000 : Int) * 29684661075977295437 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P03AtanReduced - ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (775853717500000000) (29684661075977295437) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (775853717500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29684661075977295437 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P03AtanReduced * ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P03AtanReduced * ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (775853717500000000 : Int) * 1 * (29684661075977295437 : Int) = (775853717500000000 : Int) * 29684661075977295437 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P03AtanReduced - ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P03AtanReduced * ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (775853717500000000) (29684661075977295437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P03AtanRatio = N3.frac (775853717500000000) (29684661075977295437) := rfl
  have hInt35 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29684661075977295437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (775853717500000000 : Int) * 29684661075977295437 = (775853717500000000 : Int) * 29684661075977295437 := rfl
  have hBridge38 : ((q11EdgeS000G026082P03AtanReduced - ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P03AtanReduced * ((q11EdgeS000G026082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P03AtanDown_exact : rdn q11EdgeS000G026082P03AtanRatio = q11EdgeS000G026082P03AtanDown := by
  have hBridge1 : q11EdgeS000G026082P03AtanRatio = N3.frac (775853717500000000) (29684661075977295437) := rfl
  have hInt2 : 0 < (29684661075977295437 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28737406893 : Int) * 29684661075977295437 ≤ (775853717500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23327130677258752759 rfl
  have hInt4 : (775853717500000000 : Int) * 1099511627776 < ((28737406893 : Int)+1) * 29684661075977295437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6357530398718542677 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P03AtanRatio) = N3.frac (28737406893) 1099511627776 := root129_rdn_cert (28737406893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28737406893 : Int) * 1099511627776 = (28737406893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P03AtanRatio) = q11EdgeS000G026082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P03AtanUp_exact : rup q11EdgeS000G026082P03AtanRatio = q11EdgeS000G026082P03AtanUp := by
  have hBridge1 : q11EdgeS000G026082P03AtanRatio = N3.frac (775853717500000000) (29684661075977295437) := rfl
  have hInt2 : 0 < (29684661075977295437 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28737406894 : Int)-1) * 29684661075977295437 < (775853717500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23327130677258752758 rfl
  have hInt4 : (775853717500000000 : Int) * 1099511627776 ≤ (28737406894 : Int) * 29684661075977295437 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6357530398718542678 rfl
  have hBridge5 : (rup q11EdgeS000G026082P03AtanRatio) = N3.frac (28737406894) 1099511627776 := root129_rup_cert (28737406894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P03AtanUp = N3.frac (14368703447) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28737406894 : Int) * 549755813888 = (14368703447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P03AtanRatio) = q11EdgeS000G026082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P03AtanH0 : Rat := ((993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G026082P03AtanH1 : Rat := ((822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G026082P03AtanH2 : Rat := ((135980876196432269556306065543131418502557994785135743880236899915768458357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G026082P03AtanH3 : Rat := ((16067981110094525764285307944861936711965487102071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G026082P03AtanH4 : Rat := ((13290751468766516326546895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P03AtanP1 : Rat := ((825838554933843913449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082P03AtanP2 : Rat := ((682009318815219531160911080177743403075601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082P03AtanP3 : Rat := ((563229590301776142097576062857929880228483192558816260647657849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082P03AtanP4 : Rat := ((465136710950799757599248312087547865877478604011474975461395274455055567026121511201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082P03AtanP5 : Rat := ((384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082P03AtanP6 : Rat := ((317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082P03AtanH6_exact : hsum (-q11EdgeS000G026082P03AtanDown ^ 2) 6 0 = q11EdgeS000G026082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge8 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (-825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P03AtanH5_exact : hsum (-q11EdgeS000G026082P03AtanDown ^ 2) 5 1 = q11EdgeS000G026082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge8 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (-825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-825838554933843913449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH6)) = q11EdgeS000G026082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P03AtanDown ^ 2) 5 0 q11EdgeS000G026082P03AtanH6 q11EdgeS000G026082P03AtanH5 q11EdgeS000G026082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eefb05f20ad7726b : q11EdgeS000G026082P03AtanH4 = N3.frac (13290751468766516326546895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanH4_exact : hsum (-q11EdgeS000G026082P03AtanDown ^ 2) 4 2 = q11EdgeS000G026082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge8 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (-825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P03AtanH4 = N3.frac (13290751468766516326546895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eefb05f20ad7726b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-825838554933843913449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-825838554933843913449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH5) = N3.frac (-825838554933843913449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-825838554933843913449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290751468766516326546895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH5)) = N3.frac (13290751468766516326546895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290751468766516326546895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290751468766516326546895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH5)) = q11EdgeS000G026082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P03AtanDown ^ 2) 4 1 q11EdgeS000G026082P03AtanH5 q11EdgeS000G026082P03AtanH4 q11EdgeS000G026082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5edf9fd18dc31f35 : q11EdgeS000G026082P03AtanH3 = N3.frac (16067981110094525764285307944861936711965487102071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanH3_exact : hsum (-q11EdgeS000G026082P03AtanDown ^ 2) 3 3 = q11EdgeS000G026082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge8 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (-825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P03AtanH3 = N3.frac (16067981110094525764285307944861936711965487102071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5edf9fd18dc31f35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P03AtanH4 = N3.frac (13290751468766516326546895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eefb05f20ad7726b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-825838554933843913449 : Int) * (13290751468766516326546895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1219557220772333707889316431025214892824410095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH4) = N3.frac (-1219557220772333707889316431025214892824410095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1219557220772333707889316431025214892824410095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067981110094525764285307944861936711965487102071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH4)) = N3.frac (16067981110094525764285307944861936711965487102071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067981110094525764285307944861936711965487102071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067981110094525764285307944861936711965487102071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH4)) = q11EdgeS000G026082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P03AtanDown ^ 2) 3 2 q11EdgeS000G026082P03AtanH4 q11EdgeS000G026082P03AtanH3 q11EdgeS000G026082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5a530c78e0b67bf : q11EdgeS000G026082P03AtanH2 = N3.frac (135980876196432269556306065543131418502557994785135743880236899915768458357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanH2_exact : hsum (-q11EdgeS000G026082P03AtanDown ^ 2) 2 4 = q11EdgeS000G026082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge8 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (-825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P03AtanH2 = N3.frac (135980876196432269556306065543131418502557994785135743880236899915768458357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5a530c78e0b67bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P03AtanH3 = N3.frac (16067981110094525764285307944861936711965487102071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5edf9fd18dc31f35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-825838554933843913449 : Int) * (16067981110094525764285307944861936711965487102071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13269558300664764321568402814661443231653054857383179025355516752652879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH3) = N3.frac (-13269558300664764321568402814661443231653054857383179025355516752652879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13269558300664764321568402814661443231653054857383179025355516752652879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135980876196432269556306065543131418502557994785135743880236899915768458357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH3)) = N3.frac (135980876196432269556306065543131418502557994785135743880236899915768458357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135980876196432269556306065543131418502557994785135743880236899915768458357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135980876196432269556306065543131418502557994785135743880236899915768458357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH3)) = q11EdgeS000G026082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P03AtanDown ^ 2) 2 3 q11EdgeS000G026082P03AtanH3 q11EdgeS000G026082P03AtanH2 q11EdgeS000G026082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b08546ad70b19eb6 : q11EdgeS000G026082P03AtanH1 = N3.frac (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanH1_exact : hsum (-q11EdgeS000G026082P03AtanDown ^ 2) 1 5 = q11EdgeS000G026082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge8 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (-825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P03AtanH1 = N3.frac (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b08546ad70b19eb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P03AtanH2 = N3.frac (135980876196432269556306065543131418502557994785135743880236899915768458357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5a530c78e0b67bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-825838554933843913449 : Int) * (135980876196432269556306065543131418502557994785135743880236899915768458357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-112298250296699559030818303403698594391335077271031408687002487563693124434911051394258468743293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH2) = N3.frac (-112298250296699559030818303403698594391335077271031408687002487563693124434911051394258468743293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-112298250296699559030818303403698594391335077271031408687002487563693124434911051394258468743293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH2)) = N3.frac (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH2)) = q11EdgeS000G026082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P03AtanDown ^ 2) 1 4 q11EdgeS000G026082P03AtanH2 q11EdgeS000G026082P03AtanH1 q11EdgeS000G026082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1663b379410d6f46 : q11EdgeS000G026082P03AtanH0 = N3.frac (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanH0_exact : hsum (-q11EdgeS000G026082P03AtanDown ^ 2) 0 6 = q11EdgeS000G026082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge8 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (-825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P03AtanH0 = N3.frac (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1663b379410d6f46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P03AtanH1 = N3.frac (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b08546ad70b19eb6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-825838554933843913449 : Int) * (822018114078660283044990901965066468338867235875498222203550011548863515052241878604657628064351881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-226284750486721487661429548386575525584838291718123869891923688253134024219826839423291222274278413087541441787614782523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH1) = N3.frac (-226284750486721487661429548386575525584838291718123869891923688253134024219826839423291222274278413087541441787614782523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-226284750486721487661429548386575525584838291718123869891923688253134024219826839423291222274278413087541441787614782523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH1)) = N3.frac (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P03AtanDown ^ 2)) * q11EdgeS000G026082P03AtanH1)) = q11EdgeS000G026082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P03AtanDown ^ 2) 0 5 q11EdgeS000G026082P03AtanH1 q11EdgeS000G026082P03AtanH0 q11EdgeS000G026082P03AtanH1_exact hBridge33
theorem q11EdgeS000G026082P03AtanP0_exact : (q11EdgeS000G026082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_010cb929d2a2cd0d : q11EdgeS000G026082P03AtanP1 = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanP1_exact : (q11EdgeS000G026082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P03AtanP1 = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_010cb929d2a2cd0d
  have hBridge2 : q11EdgeS000G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge10 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (825838554933843913449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03AtanP0 * (q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (825838554933843913449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (825838554933843913449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P03AtanP0 * (q11EdgeS000G026082P03AtanDown ^ 2)) = q11EdgeS000G026082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03AtanDown ^ 2) 0 q11EdgeS000G026082P03AtanP0 q11EdgeS000G026082P03AtanP1 q11EdgeS000G026082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_720d374cc946e964 : q11EdgeS000G026082P03AtanP2 = N3.frac (682009318815219531160911080177743403075601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanP2_exact : (q11EdgeS000G026082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P03AtanP2 = N3.frac (682009318815219531160911080177743403075601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_720d374cc946e964
  have hBridge2 : q11EdgeS000G026082P03AtanP1 = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_010cb929d2a2cd0d
  have hBridge3 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge10 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (825838554933843913449 : Int) * (825838554933843913449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (682009318815219531160911080177743403075601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03AtanP1 * (q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (682009318815219531160911080177743403075601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (682009318815219531160911080177743403075601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (682009318815219531160911080177743403075601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P03AtanP1 * (q11EdgeS000G026082P03AtanDown ^ 2)) = q11EdgeS000G026082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03AtanDown ^ 2) 1 q11EdgeS000G026082P03AtanP1 q11EdgeS000G026082P03AtanP2 q11EdgeS000G026082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_310693842f78013e : q11EdgeS000G026082P03AtanP3 = N3.frac (563229590301776142097576062857929880228483192558816260647657849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanP3_exact : (q11EdgeS000G026082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P03AtanP3 = N3.frac (563229590301776142097576062857929880228483192558816260647657849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_310693842f78013e
  have hBridge2 : q11EdgeS000G026082P03AtanP2 = N3.frac (682009318815219531160911080177743403075601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_720d374cc946e964
  have hBridge3 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge10 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (682009318815219531160911080177743403075601 : Int) * (825838554933843913449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (563229590301776142097576062857929880228483192558816260647657849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03AtanP2 * (q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (563229590301776142097576062857929880228483192558816260647657849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563229590301776142097576062857929880228483192558816260647657849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (563229590301776142097576062857929880228483192558816260647657849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P03AtanP2 * (q11EdgeS000G026082P03AtanDown ^ 2)) = q11EdgeS000G026082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03AtanDown ^ 2) 2 q11EdgeS000G026082P03AtanP2 q11EdgeS000G026082P03AtanP3 q11EdgeS000G026082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e81da627310b1e72 : q11EdgeS000G026082P03AtanP4 = N3.frac (465136710950799757599248312087547865877478604011474975461395274455055567026121511201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanP4_exact : (q11EdgeS000G026082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P03AtanP4 = N3.frac (465136710950799757599248312087547865877478604011474975461395274455055567026121511201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e81da627310b1e72
  have hBridge2 : q11EdgeS000G026082P03AtanP3 = N3.frac (563229590301776142097576062857929880228483192558816260647657849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_310693842f78013e
  have hBridge3 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge10 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (563229590301776142097576062857929880228483192558816260647657849 : Int) * (825838554933843913449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (465136710950799757599248312087547865877478604011474975461395274455055567026121511201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03AtanP3 * (q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (465136710950799757599248312087547865877478604011474975461395274455055567026121511201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465136710950799757599248312087547865877478604011474975461395274455055567026121511201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (465136710950799757599248312087547865877478604011474975461395274455055567026121511201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P03AtanP3 * (q11EdgeS000G026082P03AtanDown ^ 2)) = q11EdgeS000G026082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03AtanDown ^ 2) 3 q11EdgeS000G026082P03AtanP3 q11EdgeS000G026082P03AtanP4 q11EdgeS000G026082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c65195d3ffc245e9 : q11EdgeS000G026082P03AtanP5 = N3.frac (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanP5_exact : (q11EdgeS000G026082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P03AtanP5 = N3.frac (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c65195d3ffc245e9
  have hBridge2 : q11EdgeS000G026082P03AtanP4 = N3.frac (465136710950799757599248312087547865877478604011474975461395274455055567026121511201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e81da627310b1e72
  have hBridge3 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge10 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (465136710950799757599248312087547865877478604011474975461395274455055567026121511201 : Int) * (825838554933843913449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03AtanP4 * (q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P03AtanP4 * (q11EdgeS000G026082P03AtanDown ^ 2)) = q11EdgeS000G026082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03AtanDown ^ 2) 4 q11EdgeS000G026082P03AtanP4 q11EdgeS000G026082P03AtanP5 q11EdgeS000G026082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6cc7b80bb5e79b93 : q11EdgeS000G026082P03AtanP6 = N3.frac (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanP6_exact : (q11EdgeS000G026082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P03AtanP6 = N3.frac (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6cc7b80bb5e79b93
  have hBridge2 : q11EdgeS000G026082P03AtanP5 = N3.frac (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c65195d3ffc245e9
  have hBridge3 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28737406893 : Int) * (28737406893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (825838554933843913449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P03AtanDown ^ 2) = (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanDown) := pow_two q11EdgeS000G026082P03AtanDown
  have hBridge10 : (q11EdgeS000G026082P03AtanDown ^ 2) = N3.frac (825838554933843913449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384127829218289523402404916874163871742586261275907883065065337465996834981486780612955678182143728042249 : Int) * (825838554933843913449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P03AtanP5 * (q11EdgeS000G026082P03AtanDown ^ 2)) = N3.frac (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P03AtanP5 * (q11EdgeS000G026082P03AtanDown ^ 2)) = q11EdgeS000G026082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P03AtanDown ^ 2) 5 q11EdgeS000G026082P03AtanP5 q11EdgeS000G026082P03AtanP6 q11EdgeS000G026082P03AtanP5_exact hBridge19
def q11EdgeS000G026082P03AtanSeries : QI := ⟨((34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Rat) / (385 * 2 ^ 520)), ((34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G026082P03AtanShifted : QI := ⟨((34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Rat) / (385 * 2 ^ 520)), ((34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G026082P03AtanPositive : QI := ⟨((38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571 : Rat) / (7343292236328125 * 2 ^ 520)), ((38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS000G026082P03AtanValue : QI := ⟨((212297245035 : Rat) / 137438953472), ((849188980141 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5f21ae67d7c5a1bd : q11EdgeS000G026082P03AtanSeries.lo = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52872f98a72458fa : q11EdgeS000G026082P03AtanSeries.hi = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanSeries_exact : atser q11EdgeS000G026082P03AtanRatio = q11EdgeS000G026082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P03AtanRatio q11EdgeS000G026082P03AtanDown q11EdgeS000G026082P03AtanUp q11EdgeS000G026082P03AtanH0 q11EdgeS000G026082P03AtanP6 q11EdgeS000G026082P03AtanSeries
    q11EdgeS000G026082P03AtanDown_exact q11EdgeS000G026082P03AtanUp_exact q11EdgeS000G026082P03AtanH0_exact q11EdgeS000G026082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P03AtanDown = N3.frac (28737406893) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P03AtanUp = N3.frac (14368703447) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082P03AtanH0 = N3.frac (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1663b379410d6f46
  have hBridge7 : q11EdgeS000G026082P03AtanP6 = N3.frac (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6cc7b80bb5e79b93
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28737406893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28737406893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28737406893 : Int) * (993939918312973085529867451672772996091351891947532928569911928579896200452264033092990169790578786689735179767720170167237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (28563255859755089679429491463077491078299877917341623975829463688774832772101402142062475815321019191077172407401475757059089526564641 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanH0) = N3.frac (28563255859755089679429491463077491078299877917341623975829463688774832772101402142062475815321019191077172407401475757059089526564641) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28737406893 : Int) * (317227571391506605661867851693868568990827624500188422570010067670350538205813985018478027608093558490979090295110169371306801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9116297796755931531202394028522480340353055830086530454562204093749328008362018665745809202953872130367561187765568385485389539475179293 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanP6) = N3.frac (9116297796755931531202394028522480340353055830086530454562204093749328008362018665745809202953872130367561187765568385485389539475179293) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9116297796755931531202394028522480340353055830086530454562204093749328008362018665745809202953872130367561187765568385485389539475179293 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (701253676673533194707876463732498487719465833083579265735554161057640616027847589672754554073374779259043168289659106575799195344244561 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanP6) / (13 : Rat)) = N3.frac (701253676673533194707876463732498487719465833083579265735554161057640616027847589672754554073374779259043168289659106575799195344244561) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((28563255859755089679429491463077491078299877917341623975829463688774832772101402142062475815321019191077172407401475757059089526564641 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (701253676673533194707876463732498487719465833083579265735554161057640616027847589672754554073374779259043168289659106575799195344244561 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanH0) - ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanP6) / (13 : Rat))) = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((28563255859755089679429491463077491078299877917341623975829463688774832772101402142062475815321019191077172407401475757059089526564641 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (701253676673533194707876463732498487719465833083579265735554161057640616027847589672754554073374779259043168289659106575799195344244561 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (34530857501116781306395344467255857780913575880237282613887682148259351717558932176237495911864547121350544139750326726720910289999397042519097651155380078801 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanH0) + ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanP6) / (13 : Rat))) = N3.frac (34530857501116781306395344467255857780913575880237282613887682148259351717558932176237495911864547121350544139750326726720910289999397042519097651155380078801) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14368703447 : Int) * 1099511627776 - (28737406893 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082P03AtanUp - q11EdgeS000G026082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((34530857501116781306395344467255857780913575880237282613887682148259351717558932176237495911864547121350544139750326726720910289999397042519097651155380078801 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanH0) + ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P03AtanUp - q11EdgeS000G026082P03AtanDown)) = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P03AtanSeries.lo = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f21ae67d7c5a1bd
  have hBridge52 : q11EdgeS000G026082P03AtanSeries.hi = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52872f98a72458fa
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanH0) - ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanP6) / (13 : Rat))) = q11EdgeS000G026082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanH0) + ((q11EdgeS000G026082P03AtanDown * q11EdgeS000G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P03AtanUp - q11EdgeS000G026082P03AtanDown)) = q11EdgeS000G026082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7eae3065e0af352c : q11EdgeS000G026082P03AtanShifted.lo = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_910ab050a9c3d2b5 : q11EdgeS000G026082P03AtanShifted.hi = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanShifted_exact : atanS q11EdgeS000G026082P03AtanReduced = q11EdgeS000G026082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P03AtanReduced q11EdgeS000G026082P03AtanRatio q11EdgeS000G026082P03AtanIndex q11EdgeS000G026082P03AtanSeries q11EdgeS000G026082P03AtanShifted
    q11EdgeS000G026082P03AtanIndex_exact q11EdgeS000G026082P03AtanRatio_exact q11EdgeS000G026082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P03AtanSeries.lo = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f21ae67d7c5a1bd
  have hBridge5 : q11EdgeS000G026082P03AtanSeries.hi = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52872f98a72458fa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P03AtanSeries.lo) = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P03AtanSeries.hi) = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P03AtanShifted.lo = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae3065e0af352c
  have hBridge17 : q11EdgeS000G026082P03AtanShifted.hi = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_910ab050a9c3d2b5
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P03AtanSeries.lo) = q11EdgeS000G026082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P03AtanSeries.hi) = q11EdgeS000G026082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_27d93cfca6fb3b42 : q11EdgeS000G026082P03AtanPositive.lo = N3.frac (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90fb77d1757eb5fa : q11EdgeS000G026082P03AtanPositive.hi = N3.frac (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P03AtanPositive_exact : atanP q11EdgeS000G026082P03AtanMagnitude = q11EdgeS000G026082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P03AtanMagnitude q11EdgeS000G026082P03AtanReduced q11EdgeS000G026082P03AtanShifted q11EdgeS000G026082P03AtanPositive
    q11EdgeS000G026082P03AtanReduced_exact q11EdgeS000G026082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P03AtanMagnitude = N3.frac (29684661075977295437) (775853717500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (775853717500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775853717499999999 rfl
  have hInt7 : (1 : Int) * 775853717500000000 < (29684661075977295437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28908807358477295436 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P03AtanShifted.lo = N3.frac (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae3065e0af352c
  have hBridge24 : q11EdgeS000G026082P03AtanShifted.hi = N3.frac (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_910ab050a9c3d2b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (34530857502318654498267001476337772714383944907950492898813696041340127147014700295683105675610864971029988548646860095202651839814144513155623640998301796561 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P03AtanShifted.hi) = N3.frac (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (34530857501116781305855379136217237220988511003163258778343693456784995682942555472223112637523104477302523133113828146691447050416359530455732270740311766831 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P03AtanShifted.lo) = N3.frac (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P03AtanPositive.lo = N3.frac (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27d93cfca6fb3b42
  have hBridge46 : q11EdgeS000G026082P03AtanPositive.hi = N3.frac (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90fb77d1757eb5fa
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P03AtanShifted.hi) = q11EdgeS000G026082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P03AtanShifted.lo) = q11EdgeS000G026082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P03AtanValue_exact : atanI q11EdgeS000G026082P03AtanArgument = q11EdgeS000G026082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P03AtanArgument q11EdgeS000G026082P03AtanMagnitude q11EdgeS000G026082P03AtanPositive q11EdgeS000G026082P03AtanValue
    q11EdgeS000G026082P03AtanMagnitude_exact q11EdgeS000G026082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P03AtanArgument = N3.frac (29684661075977295437) (775853717500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (775853717500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775853717499999999 rfl
  have hInt7 : (0 : Int) * 775853717500000000 ≤ (29684661075977295437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29684661075977295437 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P03AtanPositive.lo = N3.frac (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27d93cfca6fb3b42
  have hBridge10 : q11EdgeS000G026082P03AtanPositive.hi = N3.frac (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90fb77d1757eb5fa
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1698377960280 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15325814136874689547374291342328581535658972509044867958169311951652598012858623439626832718626539079351671435877835228071903914272820317873207963688866579146262809826820096 rfl
  have hInt13 : (38933466723002027480970874419023947612428167598884880938811373909990011879434024332529425423468418544070647758872458536540022439718782067697767026537003497018463824660235571 : Int) * 1099511627776 < ((1698377960280 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9879293543925602851727269323243931936409171245486730920852031582687632219457370632974346992282922930710156031904377318699068961130497208637421698749328620853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P03AtanPositive.lo) = N3.frac (1698377960280) 1099511627776 := root129_rdn_cert (1698377960280 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1698377960282 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15325814286765128158487791777772864143242646109819008924896631318233906025074940049825710362958945712448972537154888193764810329054743255064645799955423246716909856564969471 rfl
  have hInt17 : (38933466723024951393000502983629588926821507012030004899155532732258365588094423119130035743599873096604663968849983903469588870556643802251306708614558529737114690257582797 : Int) * 1099511627776 ≤ (1698377960282 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9879293394035164240613768887799649328825497644712589954124712216106324207241054022775469347950516297612854930627324353006162546348574271445983862482771953283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS000G026082P03AtanPositive.hi) = N3.frac (1698377960282) 1099511627776 := root129_rup_cert (1698377960282 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P03AtanValue.lo = N3.frac (212297245035) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G026082P03AtanValue.hi = N3.frac (849188980141) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698377960280 : Int) * 137438953472 = (212297245035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P03AtanPositive.lo) = q11EdgeS000G026082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698377960282 : Int) * 549755813888 = (849188980141 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P03AtanPositive.hi) = q11EdgeS000G026082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P03 : EV := ⟨⟨((-748707577539 : Rat) / 1099511627776), ((-748707577533 : Rat) / 1099511627776)⟩, ⟨((1269161943605 : Rat) / 2199023255552), ((1269161943611 : Rat) / 2199023255552)⟩, ⟨((212297245035 : Rat) / 137438953472), ((849188980141 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G026082P03AtU_exact : edge q11EdgeS000G026082P03U q11EdgeS000G026082Y = q11EdgeS000G026082P03 := by
  refine q11Edge082_exact q11EdgeS000G026082P03U q11EdgeS000G026082Y q11EdgeS000G026082P03LogArgument q11EdgeS000G026082P03AtanArgument q11EdgeS000G026082P03LogValue q11EdgeS000G026082P03AtanValue q11EdgeS000G026082P03
    q11EdgeS000G026082P03LogArgument_exact q11EdgeS000G026082P03AtanArgument_exact q11EdgeS000G026082P03LogValue_exact q11EdgeS000G026082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P03U = N3.frac (89053983227931886311) (50020661470676101250) := rfl
  have hBridge5 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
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
  have hInt17 : 0 < (50020661470676101250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50020661470676101249 rfl
  have hInt18 : (0 : Int) * 50020661470676101250 ≤ (89053983227931886311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89053983227931886311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P03LogValue.lo = N3.frac (1269161943605) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082P03LogValue.hi = N3.frac (1269161943611) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269161943605 : Int) * (2199023255552 : Int) = (1269161943605 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.lo) = N3.frac (1269161943605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269161943611 : Int) * (2199023255552 : Int) = (1269161943611 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.hi) = N3.frac (1269161943611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P03AtanValue.lo = N3.frac (212297245035) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G026082P03AtanValue.hi = N3.frac (849188980141) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269161943605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929861311947 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929861311947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89053983227931886311 : Int) * (-929861311947 : Int) * (109996597832110652353297776640000 : Int) = (-82807853678430877740700910057517 : Int) * 50020661470676101250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.lo) - (1 : Rat))) = N3.frac (-82807853678430877740700910057517) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42967421028168223575506944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (212297245035 : Int) * (42967421028168223575506944 : Int) = (3088342627038996892734375 : Int) * 40016529176540881 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.lo) = N3.frac (3088342627038996892734375) (42967421028168223575506944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42967421028168223575506944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82807853678430877740700910057517 : Int) * 42967421028168223575506944 + (3088342627038996892734375 : Int) * 109996597832110652353297776640000) * (109996597832110652353297776640000 : Int) = (-74901696553211045695300910057517 : Int) * 109996597832110652353297776640000 * 42967421028168223575506944 := rfl
  have hBridge57 : ((q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.lo)) = N3.frac (-74901696553211045695300910057517) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269161943611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929861311941 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929861311941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50020661470676101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89053983227931886311 : Int) * (-929861311941 : Int) * (109996597832110652353297776640000 : Int) = (-82807853677896553841333318739651 : Int) * 50020661470676101250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.hi) - (1 : Rat))) = N3.frac (-82807853677896553841333318739651) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (849188980141 : Int) * (171869684112672894302027776 : Int) = (12353370508170534828140625 : Int) * 40016529176540881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.hi) = N3.frac (12353370508170534828140625) (171869684112672894302027776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109996597832110652353297776640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82807853677896553841333318739651 : Int) * 171869684112672894302027776 + (12353370508170534828140625 : Int) * 109996597832110652353297776640000) * (109996597832110652353297776640000 : Int) = (-74901696552667411551323318739651 : Int) * 109996597832110652353297776640000 * 171869684112672894302027776 := rfl
  have hBridge77 : ((q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.hi)) = N3.frac (-74901696552667411551323318739651) (109996597832110652353297776640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109996597832110652353297776640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-748707577539 : Int) * 109996597832110652353297776640000 ≤ (-74901696553211045695300910057517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6100098731146594574416434167808 rfl
  have hInt80 : (-74901696553211045695300910057517 : Int) * 1099511627776 < ((-748707577539 : Int)+1) * 109996597832110652353297776640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103896499100964057778881342472191 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.lo))) = N3.frac (-748707577539) 1099511627776 := root129_rdn_cert (-748707577539 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (109996597832110652353297776640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-748707577533 : Int)-1) * 109996597832110652353297776640000 < (-74901696552667411551323318739651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53849172130007109982458241613823 rfl
  have hInt84 : (-74901696552667411551323318739651 : Int) * 1099511627776 ≤ (-748707577533 : Int) * 109996597832110652353297776640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56147425702103542370839535026176 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.hi))) = N3.frac (-748707577533) 1099511627776 := root129_rup_cert (-748707577533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P03.g.lo = N3.frac (-748707577539) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-748707577539 : Int) * 1099511627776 = (-748707577539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.lo))) = q11EdgeS000G026082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P03.g.hi = N3.frac (-748707577533) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-748707577533 : Int) * 1099511627776 = (-748707577533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P03AtanValue.hi))) = q11EdgeS000G026082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P03.l.lo = N3.frac (1269161943605) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269161943605 : Int) * 2199023255552 = (1269161943605 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.lo) = q11EdgeS000G026082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P03.l.hi = N3.frac (1269161943611) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269161943611 : Int) * 2199023255552 = (1269161943611 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P03LogValue.hi) = q11EdgeS000G026082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P03.a.lo = N3.frac (212297245035) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212297245035 : Int) * 137438953472 = (212297245035 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G026082P03AtanValue.lo = q11EdgeS000G026082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P03.a.hi = N3.frac (849188980141) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849188980141 : Int) * 549755813888 = (849188980141 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G026082P03AtanValue.hi = q11EdgeS000G026082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P03_exact : edge (q11EdgeS000G026082X - pinnedEdge 3) q11EdgeS000G026082Y = q11EdgeS000G026082P03 := by
  rw [q11EdgeS000G026082P03U_exact]
  exact q11EdgeS000G026082P03AtU_exact

end Li2Lean.P0.Q11Data
end
