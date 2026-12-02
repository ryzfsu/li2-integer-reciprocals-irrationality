/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082F04U : Rat := ((557194422929690036149 : Rat) / 82178501983928005000)
def q11EdgeS003G036082F04LogArgument : Rat := ((312126325705975043512702447570728926750201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082F04AtanArgument : Rat := ((557194422929690036149 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082F04U_exact : q11EdgeS003G036082X + frequencyEdge 4 = q11EdgeS003G036082F04U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 2 + (9 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (557194422929690036149 : Int) * 82178501983928005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G036082X + frequencyEdge 4) = N3.frac (557194422929690036149) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082F04U = N3.frac (557194422929690036149) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (557194422929690036149 : Int) * 82178501983928005000 = (557194422929690036149 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X + frequencyEdge 4) = q11EdgeS003G036082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082F04LogArgument_exact : q11EdgeS003G036082F04U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082F04LogArgument := by
  have hBridge1 : q11EdgeS003G036082F04U = N3.frac (557194422929690036149) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557194422929690036149 : Int) * (557194422929690036149 : Int) * (6753306188322459053755329023280025000000 : Int) = (310465624943950289526725885070728926750201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082F04U * q11EdgeS003G036082F04U) = N3.frac (310465624943950289526725885070728926750201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04U ^ 2) = (q11EdgeS003G036082F04U * q11EdgeS003G036082F04U) := pow_two q11EdgeS003G036082F04U
  have hBridge8 : (q11EdgeS003G036082F04U ^ 2) = N3.frac (310465624943950289526725885070728926750201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((310465624943950289526725885070728926750201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (312126325705975043512702447570728926750201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082F04U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (312126325705975043512702447570728926750201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082F04LogArgument = N3.frac (312126325705975043512702447570728926750201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312126325705975043512702447570728926750201 : Int) * 6753306188322459053755329023280025000000 = (312126325705975043512702447570728926750201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082F04U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082F04AtanArgument_exact : q11EdgeS003G036082F04U / q11EdgeS003G036082Y = q11EdgeS003G036082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G036082F04U = N3.frac (557194422929690036149) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (557194422929690036149 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (557194422929690036149 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082F04U / q11EdgeS003G036082Y) = N3.frac (557194422929690036149) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082F04AtanArgument = N3.frac (557194422929690036149) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (557194422929690036149 : Int) * 40751696431250000000 = (557194422929690036149 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082F04U / q11EdgeS003G036082Y) = q11EdgeS003G036082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082F04LogK : Int := 6
def q11EdgeS003G036082F04LogDown : Rat := ((198506083353 : Rat) / 274877906944)
def q11EdgeS003G036082F04LogUp : Rat := ((794024333413 : Rat) / 1099511627776)
def q11EdgeS003G036082F04LogY : Rat := ((-76371823591 : Rat) / 473383990297)
theorem q11EdgeS003G036082F04LogK_exact : logRed q11EdgeS003G036082F04LogArgument = q11EdgeS003G036082F04LogK := by
  have hBridge1 : q11EdgeS003G036082F04LogArgument = N3.frac (312126325705975043512702447570728926750201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1399914464005459413213850714272140289801 : Int) * 312126325705975043512702447570728926750201 + (-64701665490634772236526865629531879844851 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082F04LogArgument.num = (312126325705975043512702447570728926750201 : Int) ∧ q11EdgeS003G036082F04LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (1399914464005459413213850714272140289801) (-64701665490634772236526865629531879844851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 312126325705975043512702447570728926750201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (312126325705975043512702447570728926750201 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 312126325705975043512702447570728926750201 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (216105798026318689720170528744960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312126325705975043512702447570728926750201 : Int) * 1 * (216105798026318689720170528744960800000000 : Int) = (312126325705975043512702447570728926750201 : Int) * 6753306188322459053755329023280025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082F04LogArgument / pow2z (5 : Int)) = N3.frac (312126325705975043512702447570728926750201) (216105798026318689720170528744960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (216105798026318689720170528744960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216105798026318689720170528744960799999999 rfl
  have hInt41 : (4 : Int) * 216105798026318689720170528744960800000000 < (312126325705975043512702447570728926750201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71955785012650371657425227732343580250602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G036082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G036082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 312126325705975043512702447570728926750201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G036082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G036082F04LogDown_exact : rdn (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK) = q11EdgeS003G036082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogArgument = N3.frac (312126325705975043512702447570728926750201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (432211596052637379440341057489921600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312126325705975043512702447570728926750201 : Int) * 1 * (432211596052637379440341057489921600000000 : Int) = (312126325705975043512702447570728926750201 : Int) * 6753306188322459053755329023280025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK) = N3.frac (312126325705975043512702447570728926750201) (432211596052637379440341057489921600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (432211596052637379440341057489921600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794024333412 : Int) * 432211596052637379440341057489921600000000 ≤ (312126325705975043512702447570728926750201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86566787212575265861290793822472045182976 rfl
  have hInt18 : (312126325705975043512702447570728926750201 : Int) * 1099511627776 < ((794024333412 : Int)+1) * 432211596052637379440341057489921600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345644808840062113579050263667449554817023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK)) = N3.frac (794024333412) 1099511627776 := root129_rdn_cert (794024333412 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F04LogDown = N3.frac (198506083353) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794024333412 : Int) * 274877906944 = (198506083353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK)) = q11EdgeS003G036082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F04LogUp_exact : rup (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK) = q11EdgeS003G036082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogArgument = N3.frac (312126325705975043512702447570728926750201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (432211596052637379440341057489921600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312126325705975043512702447570728926750201 : Int) * 1 * (432211596052637379440341057489921600000000 : Int) = (312126325705975043512702447570728926750201 : Int) * 6753306188322459053755329023280025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK) = N3.frac (312126325705975043512702447570728926750201) (432211596052637379440341057489921600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (432211596052637379440341057489921600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794024333413 : Int)-1) * 432211596052637379440341057489921600000000 < (312126325705975043512702447570728926750201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86566787212575265861290793822472045182975 rfl
  have hInt18 : (312126325705975043512702447570728926750201 : Int) * 1099511627776 ≤ (794024333413 : Int) * 432211596052637379440341057489921600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345644808840062113579050263667449554817024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK)) = N3.frac (794024333413) 1099511627776 := root129_rup_cert (794024333413 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F04LogUp = N3.frac (794024333413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794024333413 : Int) * 1099511627776 = (794024333413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082F04LogArgument / pow2z q11EdgeS003G036082F04LogK)) = q11EdgeS003G036082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F04LogY_exact : logCoordinate q11EdgeS003G036082F04LogDown = q11EdgeS003G036082F04LogY := by
  have hBridge1 : q11EdgeS003G036082F04LogDown = N3.frac (198506083353) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198506083353 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76371823591 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082F04LogDown - (1 : Rat)) = N3.frac (-76371823591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198506083353 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473383990297 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082F04LogDown + (1 : Rat)) = N3.frac (473383990297) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76371823591 : Int) * 274877906944 * (473383990297 : Int) = (-76371823591 : Int) * 274877906944 * (473383990297 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082F04LogDown - (1 : Rat)) / (q11EdgeS003G036082F04LogDown + (1 : Rat))) = N3.frac (-76371823591) (473383990297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082F04LogDown = ((q11EdgeS003G036082F04LogDown - (1 : Rat)) / (q11EdgeS003G036082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082F04LogDown = N3.frac (-76371823591) (473383990297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt23 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76371823591 : Int) * 473383990297 = (-76371823591 : Int) * 473383990297 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082F04LogDown = q11EdgeS003G036082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082F04LogH0 : Rat := ((282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676 : Rat) / 279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255)
def q11EdgeS003G036082F04LogH1 : Rat := ((422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941 : Rat) / 1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695)
def q11EdgeS003G036082F04LogH2 : Rat := ((1135221046920419675129671477129324321647580751974487887659286112648046496 : Rat) / 5570402739298818796772904994974286712489879531398189737011717423839197855)
def q11EdgeS003G036082F04LogH3 : Rat := ((5074309462714823607511860750013473723710209998095 : Rat) / 34800661495159543243407972277363521664320434022933)
def q11EdgeS003G036082F04LogH4 : Rat := ((2517510323912145508847828 : Rat) / 22185147824681508824672691)
def q11EdgeS003G036082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F04LogP1 : Rat := ((5832655438614824135281 : Rat) / 224092402269510190148209)
def q11EdgeS003G036082F04LogP2 : Rat := ((34019869465603086516498753333480029388948961 : Rat) / 50217404754919975820213524209759771521385907681)
def q11EdgeS003G036082F04LogP3 : Rat := ((198426176659516233346602843591413897437824349776642929764268393041 : Rat) / 11253338867270341003581626252473306489878544507875130781841853381493329)
def q11EdgeS003G036082F04LogP4 : Rat := ((1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521 : Rat) / 2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761)
def q11EdgeS003G036082F04LogP5 : Rat := ((6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401 : Rat) / 565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049)
def q11EdgeS003G036082F04LogP6 : Rat := ((39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681 : Rat) / 126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241)
theorem q11EdgeS003G036082F04LogH6_exact : hsum (q11EdgeS003G036082F04LogY ^ 2) 6 0 = q11EdgeS003G036082F04LogH6 := by
  have hBridge1 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt2 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge6 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge8 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082F04LogH5_exact : hsum (q11EdgeS003G036082F04LogY ^ 2) 5 1 = q11EdgeS003G036082F04LogH5 := by
  have hBridge1 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt2 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge6 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge8 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5832655438614824135281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224092402269510190148209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH6)) = q11EdgeS003G036082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 5 0 q11EdgeS003G036082F04LogH6 q11EdgeS003G036082F04LogH5 q11EdgeS003G036082F04LogH6_exact hBridge32
theorem q11EdgeS003G036082F04LogH4_exact : hsum (q11EdgeS003G036082F04LogY ^ 2) 4 2 = q11EdgeS003G036082F04LogH4 := by
  have hBridge1 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt2 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge6 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge8 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogH4 = N3.frac (2517510323912145508847828) (22185147824681508824672691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2465016424964612091630299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5832655438614824135281 : Int) * (1 : Int) * (2465016424964612091630299 : Int) = (5832655438614824135281 : Int) * 224092402269510190148209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH5) = N3.frac (5832655438614824135281) (2465016424964612091630299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2465016424964612091630299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22185147824681508824672691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2465016424964612091630299 + (5832655438614824135281 : Int) * 9) * (22185147824681508824672691 : Int) = (2517510323912145508847828 : Int) * 9 * 2465016424964612091630299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH5)) = N3.frac (2517510323912145508847828) (22185147824681508824672691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22185147824681508824672691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22185147824681508824672691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2517510323912145508847828 : Int) * 22185147824681508824672691 = (2517510323912145508847828 : Int) * 22185147824681508824672691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH5)) = q11EdgeS003G036082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 4 1 q11EdgeS003G036082F04LogH5 q11EdgeS003G036082F04LogH4 q11EdgeS003G036082F04LogH5_exact hBridge32
theorem q11EdgeS003G036082F04LogH3_exact : hsum (q11EdgeS003G036082F04LogY ^ 2) 3 3 = q11EdgeS003G036082F04LogH3 := by
  have hBridge1 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt2 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge6 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge8 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogH3 = N3.frac (5074309462714823607511860750013473723710209998095) (34800661495159543243407972277363521664320434022933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F04LogH4 = N3.frac (2517510323912145508847828) (22185147824681508824672691) := rfl
  have hInt19 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22185147824681508824672691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4971523070737077606201138896766217380617204860419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5832655438614824135281 : Int) * (2517510323912145508847828 : Int) * (4971523070737077606201138896766217380617204860419 : Int) = (14683770282535143044388836178179477584715019668 : Int) * 224092402269510190148209 * 22185147824681508824672691 := rfl
  have hBridge23 : ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH4) = N3.frac (14683770282535143044388836178179477584715019668) (4971523070737077606201138896766217380617204860419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4971523070737077606201138896766217380617204860419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34800661495159543243407972277363521664320434022933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4971523070737077606201138896766217380617204860419 + (14683770282535143044388836178179477584715019668 : Int) * 7) * (34800661495159543243407972277363521664320434022933 : Int) = (5074309462714823607511860750013473723710209998095 : Int) * 7 * 4971523070737077606201138896766217380617204860419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH4)) = N3.frac (5074309462714823607511860750013473723710209998095) (34800661495159543243407972277363521664320434022933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34800661495159543243407972277363521664320434022933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34800661495159543243407972277363521664320434022933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5074309462714823607511860750013473723710209998095 : Int) * 34800661495159543243407972277363521664320434022933 = (5074309462714823607511860750013473723710209998095 : Int) * 34800661495159543243407972277363521664320434022933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH4)) = q11EdgeS003G036082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 3 2 q11EdgeS003G036082F04LogH4 q11EdgeS003G036082F04LogH3 q11EdgeS003G036082F04LogH4_exact hBridge32
theorem q11EdgeS003G036082F04LogH2_exact : hsum (q11EdgeS003G036082F04LogY ^ 2) 2 4 = q11EdgeS003G036082F04LogH2 := by
  have hBridge1 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt2 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge6 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge8 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogH2 = N3.frac (1135221046920419675129671477129324321647580751974487887659286112648046496) (5570402739298818796772904994974286712489879531398189737011717423839197855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F04LogH3 = N3.frac (5074309462714823607511860750013473723710209998095) (34800661495159543243407972277363521664320434022933) := rfl
  have hInt19 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34800661495159543243407972277363521664320434022933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114080547859763759354580998994857342497975906279637947402343484767839571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5832655438614824135281 : Int) * (5074309462714823607511860750013473723710209998095 : Int) * (1114080547859763759354580998994857342497975906279637947402343484767839571 : Int) = (4228099812131183155018095626893395829920969138969988051388525576041385 : Int) * 224092402269510190148209 * 34800661495159543243407972277363521664320434022933 := rfl
  have hBridge23 : ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH3) = N3.frac (4228099812131183155018095626893395829920969138969988051388525576041385) (1114080547859763759354580998994857342497975906279637947402343484767839571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1114080547859763759354580998994857342497975906279637947402343484767839571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5570402739298818796772904994974286712489879531398189737011717423839197855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1114080547859763759354580998994857342497975906279637947402343484767839571 + (4228099812131183155018095626893395829920969138969988051388525576041385 : Int) * 5) * (5570402739298818796772904994974286712489879531398189737011717423839197855 : Int) = (1135221046920419675129671477129324321647580751974487887659286112648046496 : Int) * 5 * 1114080547859763759354580998994857342497975906279637947402343484767839571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH3)) = N3.frac (1135221046920419675129671477129324321647580751974487887659286112648046496) (5570402739298818796772904994974286712489879531398189737011717423839197855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5570402739298818796772904994974286712489879531398189737011717423839197855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5570402739298818796772904994974286712489879531398189737011717423839197855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1135221046920419675129671477129324321647580751974487887659286112648046496 : Int) * 5570402739298818796772904994974286712489879531398189737011717423839197855 = (1135221046920419675129671477129324321647580751974487887659286112648046496 : Int) * 5570402739298818796772904994974286712489879531398189737011717423839197855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH3)) = q11EdgeS003G036082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 2 3 q11EdgeS003G036082F04LogH3 q11EdgeS003G036082F04LogH2 q11EdgeS003G036082F04LogH3_exact hBridge32
theorem q11EdgeS003G036082F04LogH1_exact : hsum (q11EdgeS003G036082F04LogY ^ 2) 1 5 = q11EdgeS003G036082F04LogH1 := by
  have hBridge1 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt2 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge6 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge8 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogH1 = N3.frac (422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941) (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F04LogH2 = N3.frac (1135221046920419675129671477129324321647580751974487887659286112648046496) (5570402739298818796772904994974286712489879531398189737011717423839197855) := rfl
  have hInt19 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5570402739298818796772904994974286712489879531398189737011717423839197855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5832655438614824135281 : Int) * (1135221046920419675129671477129324321647580751974487887659286112648046496 : Int) * (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) = (6621353213350400269912910251015065341395069786812901760279402485037437830329852391997082025376 : Int) * 224092402269510190148209 * 5570402739298818796772904994974286712489879531398189737011717423839197855 := rfl
  have hBridge23 : ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH2) = N3.frac (6621353213350400269912910251015065341395069786812901760279402485037437830329852391997082025376) (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 + (6621353213350400269912910251015065341395069786812901760279402485037437830329852391997082025376 : Int) * 3) * (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) = (422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941 : Int) * 3 * 1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH2)) = N3.frac (422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941) (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941 : Int) * 1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 = (422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941 : Int) * 1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH2)) = q11EdgeS003G036082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 1 4 q11EdgeS003G036082F04LogH2 q11EdgeS003G036082F04LogH1 q11EdgeS003G036082F04LogH2_exact hBridge32
theorem q11EdgeS003G036082F04LogH0_exact : hsum (q11EdgeS003G036082F04LogY ^ 2) 0 6 = q11EdgeS003G036082F04LogH0 := by
  have hBridge1 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt2 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge6 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge8 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F04LogH0 = N3.frac (282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676) (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F04LogH1 = N3.frac (422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941) (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695) := rfl
  have hInt19 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5832655438614824135281 : Int) * (422716330366061200737285933292402226920370082546620108951730634751854173476389879398139123655941 : Int) * (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) = (2465558703300907595407611508112061476521752803431607942643692465152047820389806784898752699942959478079457056683354421 : Int) * 224092402269510190148209 * 1248284931458132401402119069124161484736925038279421621574353696800450206938180081018426124891695 := rfl
  have hBridge23 : ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH1) = N3.frac (2465558703300907595407611508112061476521752803431607942643692465152047820389806784898752699942959478079457056683354421) (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 + (2465558703300907595407611508112061476521752803431607942643692465152047820389806784898752699942959478079457056683354421 : Int) * 1) * (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) = (282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676 : Int) * 1 * 279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH1)) = N3.frac (282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676) (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676 : Int) * 279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 = (282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676 : Int) * 279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F04LogY ^ 2) * q11EdgeS003G036082F04LogH1)) = q11EdgeS003G036082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 0 5 q11EdgeS003G036082F04LogH1 q11EdgeS003G036082F04LogH0 q11EdgeS003G036082F04LogH1_exact hBridge32
theorem q11EdgeS003G036082F04LogP0_exact : (q11EdgeS003G036082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F04LogP0 := by
  have hBridge1 : q11EdgeS003G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082F04LogP1_exact : (q11EdgeS003G036082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F04LogP1 := by
  have hBridge1 : q11EdgeS003G036082F04LogP1 = N3.frac (5832655438614824135281) (224092402269510190148209) := rfl
  have hBridge2 : q11EdgeS003G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt4 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge8 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge10 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5832655438614824135281 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 1 * 224092402269510190148209 := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogP0 * (q11EdgeS003G036082F04LogY ^ 2)) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5832655438614824135281 : Int) * 224092402269510190148209 = (5832655438614824135281 : Int) * 224092402269510190148209 := rfl
  have hBridge19 : (q11EdgeS003G036082F04LogP0 * (q11EdgeS003G036082F04LogY ^ 2)) = q11EdgeS003G036082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 0 q11EdgeS003G036082F04LogP0 q11EdgeS003G036082F04LogP1 q11EdgeS003G036082F04LogP0_exact hBridge19
theorem q11EdgeS003G036082F04LogP2_exact : (q11EdgeS003G036082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F04LogP2 := by
  have hBridge1 : q11EdgeS003G036082F04LogP2 = N3.frac (34019869465603086516498753333480029388948961) (50217404754919975820213524209759771521385907681) := rfl
  have hBridge2 : q11EdgeS003G036082F04LogP1 = N3.frac (5832655438614824135281) (224092402269510190148209) := rfl
  have hBridge3 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt4 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge8 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge10 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge9.trans hBridge8
  have hInt11 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50217404754919975820213524209759771521385907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5832655438614824135281 : Int) * (5832655438614824135281 : Int) * (50217404754919975820213524209759771521385907681 : Int) = (34019869465603086516498753333480029388948961 : Int) * 224092402269510190148209 * 224092402269510190148209 := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogP1 * (q11EdgeS003G036082F04LogY ^ 2)) = N3.frac (34019869465603086516498753333480029388948961) (50217404754919975820213524209759771521385907681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50217404754919975820213524209759771521385907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50217404754919975820213524209759771521385907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34019869465603086516498753333480029388948961 : Int) * 50217404754919975820213524209759771521385907681 = (34019869465603086516498753333480029388948961 : Int) * 50217404754919975820213524209759771521385907681 := rfl
  have hBridge19 : (q11EdgeS003G036082F04LogP1 * (q11EdgeS003G036082F04LogY ^ 2)) = q11EdgeS003G036082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 1 q11EdgeS003G036082F04LogP1 q11EdgeS003G036082F04LogP2 q11EdgeS003G036082F04LogP1_exact hBridge19
theorem q11EdgeS003G036082F04LogP3_exact : (q11EdgeS003G036082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F04LogP3 := by
  have hBridge1 : q11EdgeS003G036082F04LogP3 = N3.frac (198426176659516233346602843591413897437824349776642929764268393041) (11253338867270341003581626252473306489878544507875130781841853381493329) := rfl
  have hBridge2 : q11EdgeS003G036082F04LogP2 = N3.frac (34019869465603086516498753333480029388948961) (50217404754919975820213524209759771521385907681) := rfl
  have hBridge3 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt4 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge8 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge10 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge9.trans hBridge8
  have hInt11 : (50217404754919975820213524209759771521385907681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11253338867270341003581626252473306489878544507875130781841853381493329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34019869465603086516498753333480029388948961 : Int) * (5832655438614824135281 : Int) * (11253338867270341003581626252473306489878544507875130781841853381493329 : Int) = (198426176659516233346602843591413897437824349776642929764268393041 : Int) * 50217404754919975820213524209759771521385907681 * 224092402269510190148209 := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogP2 * (q11EdgeS003G036082F04LogY ^ 2)) = N3.frac (198426176659516233346602843591413897437824349776642929764268393041) (11253338867270341003581626252473306489878544507875130781841853381493329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11253338867270341003581626252473306489878544507875130781841853381493329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11253338867270341003581626252473306489878544507875130781841853381493329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198426176659516233346602843591413897437824349776642929764268393041 : Int) * 11253338867270341003581626252473306489878544507875130781841853381493329 = (198426176659516233346602843591413897437824349776642929764268393041 : Int) * 11253338867270341003581626252473306489878544507875130781841853381493329 := rfl
  have hBridge19 : (q11EdgeS003G036082F04LogP2 * (q11EdgeS003G036082F04LogY ^ 2)) = q11EdgeS003G036082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 2 q11EdgeS003G036082F04LogP2 q11EdgeS003G036082F04LogP3 q11EdgeS003G036082F04LogP2_exact hBridge19
theorem q11EdgeS003G036082F04LogP4_exact : (q11EdgeS003G036082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F04LogP4 := by
  have hBridge1 : q11EdgeS003G036082F04LogP4 = N3.frac (1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521) (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761) := rfl
  have hBridge2 : q11EdgeS003G036082F04LogP3 = N3.frac (198426176659516233346602843591413897437824349776642929764268393041) (11253338867270341003581626252473306489878544507875130781841853381493329) := rfl
  have hBridge3 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt4 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge8 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge10 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge9.trans hBridge8
  have hInt11 : (11253338867270341003581626252473306489878544507875130781841853381493329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198426176659516233346602843591413897437824349776642929764268393041 : Int) * (5832655438614824135281 : Int) * (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 : Int) = (1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521 : Int) * 11253338867270341003581626252473306489878544507875130781841853381493329 * 224092402269510190148209 := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogP3 * (q11EdgeS003G036082F04LogY ^ 2)) = N3.frac (1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521) (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521 : Int) * 2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 = (1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521 : Int) * 2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 := rfl
  have hBridge19 : (q11EdgeS003G036082F04LogP3 * (q11EdgeS003G036082F04LogY ^ 2)) = q11EdgeS003G036082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 3 q11EdgeS003G036082F04LogP3 q11EdgeS003G036082F04LogP4 q11EdgeS003G036082F04LogP3_exact hBridge19
theorem q11EdgeS003G036082F04LogP5_exact : (q11EdgeS003G036082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F04LogP5 := by
  have hBridge1 : q11EdgeS003G036082F04LogP5 = N3.frac (6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401) (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049) := rfl
  have hBridge2 : q11EdgeS003G036082F04LogP4 = N3.frac (1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521) (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761) := rfl
  have hBridge3 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt4 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge8 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge10 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge9.trans hBridge8
  have hInt11 : (2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1157351518456673235360142027826831029069527202581926846987202675545528738881032262979521 : Int) * (5832655438614824135281 : Int) * (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 : Int) = (6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401 : Int) * 2521787740319459396771957715402346433811969774301861861766371104647374155430666830340254797761 * 224092402269510190148209 := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogP4 * (q11EdgeS003G036082F04LogY ^ 2)) = N3.frac (6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401) (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401 : Int) * 565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 = (6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401 : Int) * 565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 := rfl
  have hBridge19 : (q11EdgeS003G036082F04LogP4 * (q11EdgeS003G036082F04LogY ^ 2)) = q11EdgeS003G036082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 4 q11EdgeS003G036082F04LogP4 q11EdgeS003G036082F04LogP5 q11EdgeS003G036082F04LogP4_exact hBridge19
theorem q11EdgeS003G036082F04LogP6_exact : (q11EdgeS003G036082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F04LogP6 := by
  have hBridge1 : q11EdgeS003G036082F04LogP6 = N3.frac (39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681) (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241) := rfl
  have hBridge2 : q11EdgeS003G036082F04LogP5 = N3.frac (6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401) (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049) := rfl
  have hBridge3 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hInt4 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge8 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge10 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge9.trans hBridge8
  have hInt11 : (565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6750432628515440160163662720650789238881491145286574700953041686186483500485104175549414347904244587436580401 : Int) * (5832655438614824135281 : Int) * (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 : Int) = (39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681 : Int) * 565113472741987396971018852613246677075285717939254858430608199661736494177735261152565400396210247372877507911360049 * 224092402269510190148209 := rfl
  have hBridge15 : (q11EdgeS003G036082F04LogP5 * (q11EdgeS003G036082F04LogY ^ 2)) = N3.frac (39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681) (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681 : Int) * 126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 = (39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681 : Int) * 126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 := rfl
  have hBridge19 : (q11EdgeS003G036082F04LogP5 * (q11EdgeS003G036082F04LogY ^ 2)) = q11EdgeS003G036082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04LogY ^ 2) 5 q11EdgeS003G036082F04LogP5 q11EdgeS003G036082F04LogP6 q11EdgeS003G036082F04LogP5_exact hBridge19
def q11EdgeS003G036082F04LogPositive : QI := ⟨((2107420635729 : Rat) / 549755813888), ((4214841271687 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082F04LogPositive_exact : logPos q11EdgeS003G036082F04LogArgument q11EdgeS003G036082F04LogK = q11EdgeS003G036082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082F04LogArgument q11EdgeS003G036082F04LogK q11EdgeS003G036082F04LogDown q11EdgeS003G036082F04LogUp q11EdgeS003G036082F04LogY q11EdgeS003G036082F04LogH0 q11EdgeS003G036082F04LogP6 q11EdgeS003G036082F04LogPositive
    q11EdgeS003G036082F04LogDown_exact q11EdgeS003G036082F04LogUp_exact q11EdgeS003G036082F04LogY_exact q11EdgeS003G036082F04LogH0_exact q11EdgeS003G036082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F04LogDown = N3.frac (198506083353) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G036082F04LogUp = N3.frac (794024333413) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082F04LogY = N3.frac (-76371823591) (473383990297) := rfl
  have hBridge7 : q11EdgeS003G036082F04LogH0 = N3.frac (282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676) (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255) := rfl
  have hBridge8 : q11EdgeS003G036082F04LogP6 = N3.frac (39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681) (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198506083353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198506083352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473383990297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473383990296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76371823591 : Int) * 1 < (0 : Int) * 473383990297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76371823590 rfl
  have hBridge16 : q11EdgeS003G036082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082F04LogY) = N3.frac (76371823591) (473383990297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76371823591) (473383990297))
  have hInt18 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76371823591 : Int) * (282196727710584669096061943551669166628788183183362762865794751297711612438368761055418625896067031927653823472806578676 : Int) * (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 : Int) = (-21551878706670233651673552185736677587367795308185173731744842354122549587135260379129662271590055663089742480781839012307734345516 : Int) * 473383990297 * 279731169007283761500654332043557105152266430379931154923151058832559564617978954270519873196124072449574366416123224255 := rfl
  have hBridge22 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0) = N3.frac (-21551878706670233651673552185736677587367795308185173731744842354122549587135260379129662271590055663089742480781839012307734345516) (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21551878706670233651673552185736677587367795308185173731744842354122549587135260379129662271590055663089742480781839012307734345516 : Int) * (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 : Int) = (-43103757413340467303347104371473355174735590616370347463489684708245099174270520758259324543180111326179484961563678024615468691032 : Int) * 1 * 132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) = N3.frac (-43103757413340467303347104371473355174735590616370347463489684708245099174270520758259324543180111326179484961563678024615468691032) (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59948229291274075312837787085239549120692484181954555165535077301189153287378421632511214444538395410867538255110819079523530546219373368403057757755577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76371823591 : Int) * (39372947583713544820741831736831424828815867721470080934943659003028147492498069388210726352772287195730238829077090779472457227681 : Int) * (59948229291274075312837787085239549120692484181954555165535077301189153287378421632511214444538395410867538255110819079523530546219373368403057757755577 : Int) = (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471 : Int) * 473383990297 * 126637635661617321534970886086268350463374952951687686224630948107209459490882258531217297105393991399171574876363819024051650534434071502241 := rfl
  have hBridge32 : ((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) = N3.frac (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471) (59948229291274075312837787085239549120692484181954555165535077301189153287378421632511214444538395410867538255110819079523530546219373368403057757755577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (473383990297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76371823591 : Int) * (-76371823591 : Int) * (224092402269510190148209 : Int) = (5832655438614824135281 : Int) * 473383990297 * 473383990297 := rfl
  have hBridge37 : (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) = N3.frac (5832655438614824135281) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082F04LogY ^ 2) = (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogY) := pow_two q11EdgeS003G036082F04LogY
  have hBridge39 : (q11EdgeS003G036082F04LogY ^ 2) = N3.frac (5832655438614824135281) (224092402269510190148209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 224092402269510190148209 - (5832655438614824135281 : Int) * 1) * (224092402269510190148209 : Int) = (218259746830895366012928 : Int) * 1 * 224092402269510190148209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2)) = N3.frac (218259746830895366012928) (224092402269510190148209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (59948229291274075312837787085239549120692484181954555165535077301189153287378421632511214444538395410867538255110819079523530546219373368403057757755577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (224092402269510190148209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (58387902559667377262321889150173769309713964548775161488974856269348047311992365839699985291305429453582319651357983044224563761736935143591828137181184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218259746830895366012928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471 : Int) * 224092402269510190148209 * (58387902559667377262321889150173769309713964548775161488974856269348047311992365839699985291305429453582319651357983044224563761736935143591828137181184 : Int) = (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471 : Int) * 59948229291274075312837787085239549120692484181954555165535077301189153287378421632511214444538395410867538255110819079523530546219373368403057757755577 * (218259746830895366012928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))) = N3.frac (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471) (58387902559667377262321889150173769309713964548775161488974856269348047311992365839699985291305429453582319651357983044224563761736935143591828137181184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (58387902559667377262321889150173769309713964548775161488974856269348047311992365839699985291305429453582319651357983044224563761736935143591828137181184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471 : Int) * (29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 : Int) = (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471 : Int) * 1 * 58387902559667377262321889150173769309713964548775161488974856269348047311992365839699985291305429453582319651357983044224563761736935143591828137181184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2)))) = N3.frac (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471) (29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G036082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G036082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((794024333413 : Int) * 274877906944 - (198506083353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G036082F04LogUp - q11EdgeS003G036082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794024333412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198506083353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (794024333412 : Int) = (1 : Int) * 1099511627776 * (198506083353 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082F04LogUp - q11EdgeS003G036082F04LogDown) / q11EdgeS003G036082F04LogDown) = N3.frac (1) (794024333412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43103757413340467303347104371473355174735590616370347463489684708245099174270520758259324543180111326179484961563678024615468691032 : Int) * 29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 - (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471 : Int) * 132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735) * (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) = (-1567969197245488944448280022108042040254450027458582221373739520609676315764215750826491330534627871858546073682238009321489791482264741705365354738651331 : Int) * 132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 * 29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) = N3.frac (-1567969197245488944448280022108042040254450027458582221373739520609676315764215750826491330534627871858546073682238009321489791482264741705365354738651331) (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1567969197245488944448280022108042040254450027458582221373739520609676315764215750826491330534627871858546073682238009321489791482264741705365354738651331 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680) * (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 : Int) = (1760995747717421340891695127602886618113778087541617926606089986232262337281798309066713697516328116646027672704541895478764261472887365777028160362415310096304299788461 : Int) * 4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) + ((q11EdgeS003G036082F04LogK : Rat) * L2.lo)) = N3.frac (1760995747717421340891695127602886618113778087541617926606089986232262337281798309066713697516328116646027672704541895478764261472887365777028160362415310096304299788461) (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43103757413340467303347104371473355174735590616370347463489684708245099174270520758259324543180111326179484961563678024615468691032 : Int) * 29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 + (3006983807121060549726966891159494714331502823045704144348009472903324615104591551224506888147899951505897888278573978349363187435746254022471 : Int) * 132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735) * (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) = (-1567969196253184288098330040698142966171816771729186289768657152974833189706118627841976118630540598769739089685291706189560378626974889851569090911235901 : Int) * 132420256995112483276551412479258252846765900586532155865668944615057653084791893800145986366219668290477436893309999055085275053735 * 29193951279833688631160944575086884654856982274387580744487428134674023655996182919849992645652714726791159825678991522112281880868467571795914068590592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) = N3.frac (-1567969196253184288098330040698142966171816771729186289768657152974833189706118627841976118630540598769739089685291706189560378626974889851569090911235901) (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794024333412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1567969196253184288098330040698142966171816771729186289768657152974833189706118627841976118630540598769739089685291706189560378626974889851569090911235901 : Int) * 794024333412 + (1 : Int) * 4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680) * (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) = (-1567969196247117720918362858324658856942365886669826733049860962814882014385750543264336708509606922274074285904389638779611895564240146823868221922963261 : Int) * 4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 * 794024333412 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) + ((q11EdgeS003G036082F04LogUp - q11EdgeS003G036082F04LogDown) / q11EdgeS003G036082F04LogDown)) = N3.frac (-1567969196247117720918362858324658856942365886669826733049860962814882014385750543264336708509606922274074285904389638779611895564240146823868221922963261) (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1567969196247117720918362858324658856942365886669826733049860962814882014385750543264336708509606922274074285904389638779611895564240146823868221922963261 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680) * (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 : Int) = (1760995747812633440306407954861036579113928145898674687788129911831020844658994407529341290122344005878198090537588289647751644757021925073482427089648038376951382587219 : Int) * 4817001961172558624141555854889335968051402075273950822840425642221213903239370181775248786532697929920541371237033601148526510343297149346325821317447680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) + ((q11EdgeS003G036082F04LogUp - q11EdgeS003G036082F04LogDown) / q11EdgeS003G036082F04LogDown)) + ((q11EdgeS003G036082F04LogK : Rat) * L2.hi)) = N3.frac (1760995747812633440306407954861036579113928145898674687788129911831020844658994407529341290122344005878198090537588289647751644757021925073482427089648038376951382587219) (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4214841271458 : Int) * 459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 ≤ (1760995747717421340891695127602886618113778087541617926606089986232262337281798309066713697516328116646027672704541895478764261472887365777028160362415310096304299788461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196714021818208259366026354070920867171276011446479133966538455443202156383074450111245510915919155996700270981112041006552471224742293880218267987347982238646571892736 rfl
  have hInt115 : (1760995747717421340891695127602886618113778087541617926606089986232262337281798309066713697516328116646027672704541895478764261472887365777028160362415310096304299788461 : Int) * 1099511627776 < ((4214841271458 : Int)+1) * 459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262671083426672285691418776743568112936165134953395631700463806884107824318312018945384507941340396951349405078327961544385802237867679011238891180652017761353428107263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) + ((q11EdgeS003G036082F04LogK : Rat) * L2.lo))) = N3.frac (4214841271458) 1099511627776 := root129_rdn_cert (4214841271458 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4214841271687 : Int)-1) * 459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 < (1760995747812633440306407954861036579113928145898674687788129911831020844658994407529341290122344005878198090537588289647751644757021925073482427089648038376951382587219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143720437426681568464103109953341047103566335966241013202920535845513199866994953532313431244547980888273587099424071738228129210492629028119237519131748886904982994943 rfl
  have hInt119 : (1760995747812633440306407954861036579113928145898674687788129911831020844658994407529341290122344005878198090537588289647751644757021925073482427089648038376951382587219 : Int) * 1099511627776 ≤ (4214841271687 : Int) * 459385105244880545057445130814488980107441146399874765667002262327309980701386469056630018857259552948049676059440002550938273462609972891457159168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315664667818198976593342020861147933003874810433633752464081726481796780834391515524316587612711572059776088960015930812710144252117343863337921648868251113095017005056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) + ((q11EdgeS003G036082F04LogUp - q11EdgeS003G036082F04LogDown) / q11EdgeS003G036082F04LogDown)) + ((q11EdgeS003G036082F04LogK : Rat) * L2.hi))) = N3.frac (4214841271687) 1099511627776 := root129_rup_cert (4214841271687 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082F04LogPositive.lo = N3.frac (2107420635729) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G036082F04LogPositive.hi = N3.frac (4214841271687) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4214841271458 : Int) * 549755813888 = (2107420635729 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) + ((q11EdgeS003G036082F04LogK : Rat) * L2.lo))) = q11EdgeS003G036082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4214841271687 : Int) * 1099511627776 = (4214841271687 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082F04LogY * q11EdgeS003G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082F04LogY) * q11EdgeS003G036082F04LogP6) / ((1 : Rat) - (q11EdgeS003G036082F04LogY ^ 2))))) + ((q11EdgeS003G036082F04LogUp - q11EdgeS003G036082F04LogDown) / q11EdgeS003G036082F04LogDown)) + ((q11EdgeS003G036082F04LogK : Rat) * L2.hi))) = q11EdgeS003G036082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082F04LogValue : QI := ⟨((2107420635729 : Rat) / 549755813888), ((4214841271687 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082F04LogValue_exact : logI q11EdgeS003G036082F04LogArgument = q11EdgeS003G036082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082F04LogArgument q11EdgeS003G036082F04LogK q11EdgeS003G036082F04LogPositive q11EdgeS003G036082F04LogValue q11EdgeS003G036082F04LogK_exact q11EdgeS003G036082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F04LogArgument = N3.frac (312126325705975043512702447570728926750201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (312126325705975043512702447570728926750201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312126325705975043512702447570728926750200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F04LogPositive.lo = N3.frac (2107420635729) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G036082F04LogPositive.hi = N3.frac (4214841271687) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082F04LogValue.lo = N3.frac (2107420635729) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G036082F04LogValue.hi = N3.frac (4214841271687) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2107420635729 : Int) * 549755813888 = (2107420635729 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G036082F04LogPositive.lo = q11EdgeS003G036082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4214841271687 : Int) * 1099511627776 = (4214841271687 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082F04LogPositive.hi = q11EdgeS003G036082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082F04AtanMagnitude : Rat := ((557194422929690036149 : Rat) / 40751696431250000000)
def q11EdgeS003G036082F04AtanReduced : Rat := ((40751696431250000000 : Rat) / 557194422929690036149)
def q11EdgeS003G036082F04AtanRatio : Rat := ((40751696431250000000 : Rat) / 557194422929690036149)
def q11EdgeS003G036082F04AtanDown : Rat := ((80415313279 : Rat) / 1099511627776)
def q11EdgeS003G036082F04AtanUp : Rat := ((628244635 : Rat) / 8589934592)
def q11EdgeS003G036082F04AtanIndex : Nat := 0
theorem q11EdgeS003G036082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082F04AtanArgument = q11EdgeS003G036082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082F04AtanArgument = N3.frac (557194422929690036149) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (557194422929690036149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557194422929690036149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082F04AtanMagnitude = N3.frac (557194422929690036149) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (557194422929690036149 : Int) * 40751696431250000000 = (557194422929690036149 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082F04AtanArgument = q11EdgeS003G036082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082F04AtanMagnitude = q11EdgeS003G036082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G036082F04AtanMagnitude = N3.frac (557194422929690036149) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (557194422929690036149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516442726498440036148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (557194422929690036149 : Int) = (40751696431250000000 : Int) * 1 * (557194422929690036149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082F04AtanMagnitude) = N3.frac (40751696431250000000) (557194422929690036149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082F04AtanReduced = N3.frac (40751696431250000000) (557194422929690036149) := rfl
  have hInt14 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 557194422929690036149 = (40751696431250000000 : Int) * 557194422929690036149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082F04AtanMagnitude) = q11EdgeS003G036082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082F04AtanIndex_exact : atIdx q11EdgeS003G036082F04AtanReduced = q11EdgeS003G036082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G036082F04AtanReduced = N3.frac (40751696431250000000) (557194422929690036149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (557194422929690036149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557194422929690036148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (40751696431250000000 : Int) * 8 < (1 : Int) * 557194422929690036149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231180851479690036148 rfl
  have hBridge13 : q11EdgeS003G036082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G036082F04AtanIndex]
theorem q11EdgeS003G036082F04AtanRatio_exact : (q11EdgeS003G036082F04AtanReduced - (q11EdgeS003G036082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082F04AtanReduced * ((q11EdgeS003G036082F04AtanIndex : Rat) / 4)) = q11EdgeS003G036082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G036082F04AtanReduced = N3.frac (40751696431250000000) (557194422929690036149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G036082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G036082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G036082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 1 - (0 : Int) * 557194422929690036149) * (557194422929690036149 : Int) = (40751696431250000000 : Int) * 557194422929690036149 * 1 := rfl
  have hBridge16 : (q11EdgeS003G036082F04AtanReduced - ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (40751696431250000000) (557194422929690036149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 557194422929690036149 * 1 := rfl
  have hBridge22 : (q11EdgeS003G036082F04AtanReduced * ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082F04AtanReduced * ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (40751696431250000000 : Int) * 1 * (557194422929690036149 : Int) = (40751696431250000000 : Int) * 557194422929690036149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F04AtanReduced - ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F04AtanReduced * ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (40751696431250000000) (557194422929690036149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082F04AtanRatio = N3.frac (40751696431250000000) (557194422929690036149) := rfl
  have hInt35 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (557194422929690036149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (40751696431250000000 : Int) * 557194422929690036149 = (40751696431250000000 : Int) * 557194422929690036149 := rfl
  have hBridge38 : ((q11EdgeS003G036082F04AtanReduced - ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F04AtanReduced * ((q11EdgeS003G036082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082F04AtanDown_exact : rdn q11EdgeS003G036082F04AtanRatio = q11EdgeS003G036082F04AtanDown := by
  have hBridge1 : q11EdgeS003G036082F04AtanRatio = N3.frac (40751696431250000000) (557194422929690036149) := rfl
  have hInt2 : 0 < (557194422929690036149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80415313279 : Int) * 557194422929690036149 ≤ (40751696431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554452327113330277429 rfl
  have hInt4 : (40751696431250000000 : Int) * 1099511627776 < ((80415313279 : Int)+1) * 557194422929690036149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2742095816359758719 rfl
  have hBridge5 : (rdn q11EdgeS003G036082F04AtanRatio) = N3.frac (80415313279) 1099511627776 := root129_rdn_cert (80415313279 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80415313279 : Int) * 1099511627776 = (80415313279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082F04AtanRatio) = q11EdgeS003G036082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082F04AtanUp_exact : rup q11EdgeS003G036082F04AtanRatio = q11EdgeS003G036082F04AtanUp := by
  have hBridge1 : q11EdgeS003G036082F04AtanRatio = N3.frac (40751696431250000000) (557194422929690036149) := rfl
  have hInt2 : 0 < (557194422929690036149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80415313280 : Int)-1) * 557194422929690036149 < (40751696431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554452327113330277428 rfl
  have hInt4 : (40751696431250000000 : Int) * 1099511627776 ≤ (80415313280 : Int) * 557194422929690036149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2742095816359758720 rfl
  have hBridge5 : (rup q11EdgeS003G036082F04AtanRatio) = N3.frac (80415313280) 1099511627776 := root129_rup_cert (80415313280 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F04AtanUp = N3.frac (628244635) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80415313280 : Int) * 8589934592 = (628244635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082F04AtanRatio) = q11EdgeS003G036082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082F04AtanH0 : Rat := ((1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G036082F04AtanH1 : Rat := ((351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G036082F04AtanH2 : Rat := ((174252308442051581505438013736061614420783682921971425795618921156926962899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G036082F04AtanH3 : Rat := ((144089336217886489824572854797916936496115776108095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G036082F04AtanH4 : Rat := ((13239984412273083498181367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F04AtanP1 : Rat := ((6466622609759713731841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082F04AtanP2 : Rat := ((41817207977055530870958712540685778857249281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082F04AtanP3 : Rat := ((270416102581451556306059163681995914436779543664592636684524056321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082F04AtanP4 : Rat := ((1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082F04AtanP5 : Rat := ((11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082F04AtanP6 : Rat := ((73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082F04AtanH6_exact : hsum (-q11EdgeS003G036082F04AtanDown ^ 2) 6 0 = q11EdgeS003G036082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge8 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (-6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082F04AtanH5_exact : hsum (-q11EdgeS003G036082F04AtanDown ^ 2) 5 1 = q11EdgeS003G036082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge8 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (-6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6466622609759713731841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH6)) = q11EdgeS003G036082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F04AtanDown ^ 2) 5 0 q11EdgeS003G036082F04AtanH6 q11EdgeS003G036082F04AtanH5 q11EdgeS003G036082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7320041d9e206746 : q11EdgeS003G036082F04AtanH4 = N3.frac (13239984412273083498181367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanH4_exact : hsum (-q11EdgeS003G036082F04AtanDown ^ 2) 4 2 = q11EdgeS003G036082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge8 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (-6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F04AtanH4 = N3.frac (13239984412273083498181367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7320041d9e206746
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6466622609759713731841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6466622609759713731841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH5) = N3.frac (-6466622609759713731841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6466622609759713731841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239984412273083498181367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH5)) = N3.frac (13239984412273083498181367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239984412273083498181367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239984412273083498181367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH5)) = q11EdgeS003G036082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F04AtanDown ^ 2) 4 1 q11EdgeS003G036082F04AtanH5 q11EdgeS003G036082F04AtanH4 q11EdgeS003G036082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fac890f46c44f1ff : q11EdgeS003G036082F04AtanH3 = N3.frac (144089336217886489824572854797916936496115776108095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanH3_exact : hsum (-q11EdgeS003G036082F04AtanDown ^ 2) 3 3 = q11EdgeS003G036082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge8 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (-6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F04AtanH3 = N3.frac (144089336217886489824572854797916936496115776108095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac890f46c44f1ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F04AtanH4 = N3.frac (13239984412273083498181367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7320041d9e206746
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6466622609759713731841 : Int) * (13239984412273083498181367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-85617982553271296798849091570726064260220806647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH4) = N3.frac (-85617982553271296798849091570726064260220806647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-85617982553271296798849091570726064260220806647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144089336217886489824572854797916936496115776108095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH4)) = N3.frac (144089336217886489824572854797916936496115776108095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144089336217886489824572854797916936496115776108095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144089336217886489824572854797916936496115776108095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH4)) = q11EdgeS003G036082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F04AtanDown ^ 2) 3 2 q11EdgeS003G036082F04AtanH4 q11EdgeS003G036082F04AtanH3 q11EdgeS003G036082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_086ca6694927c069 : q11EdgeS003G036082F04AtanH2 = N3.frac (174252308442051581505438013736061614420783682921971425795618921156926962899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanH2_exact : hsum (-q11EdgeS003G036082F04AtanDown ^ 2) 2 4 = q11EdgeS003G036082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge8 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (-6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F04AtanH2 = N3.frac (174252308442051581505438013736061614420783682921971425795618921156926962899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_086ca6694927c069
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F04AtanH3 = N3.frac (144089336217886489824572854797916936496115776108095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac890f46c44f1ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6466622609759713731841 : Int) * (144089336217886489824572854797916936496115776108095 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-133110194201693424661687767497463729227444573742970211684018554208478985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH3) = N3.frac (-133110194201693424661687767497463729227444573742970211684018554208478985) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-133110194201693424661687767497463729227444573742970211684018554208478985 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174252308442051581505438013736061614420783682921971425795618921156926962899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH3)) = N3.frac (174252308442051581505438013736061614420783682921971425795618921156926962899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174252308442051581505438013736061614420783682921971425795618921156926962899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174252308442051581505438013736061614420783682921971425795618921156926962899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH3)) = q11EdgeS003G036082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F04AtanDown ^ 2) 2 3 q11EdgeS003G036082F04AtanH3 q11EdgeS003G036082F04AtanH2 q11EdgeS003G036082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f99fd0c30c9cc05 : q11EdgeS003G036082F04AtanH1 = N3.frac (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanH1_exact : hsum (-q11EdgeS003G036082F04AtanDown ^ 2) 1 5 = q11EdgeS003G036082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge8 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (-6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F04AtanH1 = N3.frac (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f99fd0c30c9cc05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F04AtanH2 = N3.frac (174252308442051581505438013736061614420783682921971425795618921156926962899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_086ca6694927c069
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6466622609759713731841 : Int) * (174252308442051581505438013736061614420783682921971425795618921156926962899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1126823917574194194835691711753380884681206191371032398326366099805529598384816915662473441967059 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH2) = N3.frac (-1126823917574194194835691711753380884681206191371032398326366099805529598384816915662473441967059) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1126823917574194194835691711753380884681206191371032398326366099805529598384816915662473441967059 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH2)) = N3.frac (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH2)) = q11EdgeS003G036082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F04AtanDown ^ 2) 1 4 q11EdgeS003G036082F04AtanH2 q11EdgeS003G036082F04AtanH1 q11EdgeS003G036082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7fde402da1b3519 : q11EdgeS003G036082F04AtanH0 = N3.frac (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanH0_exact : hsum (-q11EdgeS003G036082F04AtanDown ^ 2) 0 6 = q11EdgeS003G036082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge8 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (-6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F04AtanH0 = N3.frac (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7fde402da1b3519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F04AtanH1 = N3.frac (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f99fd0c30c9cc05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6466622609759713731841 : Int) * (351311037009375969400342889806222718024765039997476674642935499190860725155420873838126270902567981 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2271795894982962207668874185393076977028073128015060471989818334912656675717524699100868166409957096308453281155706783021 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH1) = N3.frac (-2271795894982962207668874185393076977028073128015060471989818334912656675717524699100868166409957096308453281155706783021) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2271795894982962207668874185393076977028073128015060471989818334912656675717524699100868166409957096308453281155706783021 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH1)) = N3.frac (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F04AtanDown ^ 2)) * q11EdgeS003G036082F04AtanH1)) = q11EdgeS003G036082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F04AtanDown ^ 2) 0 5 q11EdgeS003G036082F04AtanH1 q11EdgeS003G036082F04AtanH0 q11EdgeS003G036082F04AtanH1_exact hBridge33
theorem q11EdgeS003G036082F04AtanP0_exact : (q11EdgeS003G036082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ca5652d271f9681 : q11EdgeS003G036082F04AtanP1 = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanP1_exact : (q11EdgeS003G036082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G036082F04AtanP1 = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ca5652d271f9681
  have hBridge2 : q11EdgeS003G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge10 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6466622609759713731841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04AtanP0 * (q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6466622609759713731841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6466622609759713731841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F04AtanP0 * (q11EdgeS003G036082F04AtanDown ^ 2)) = q11EdgeS003G036082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04AtanDown ^ 2) 0 q11EdgeS003G036082F04AtanP0 q11EdgeS003G036082F04AtanP1 q11EdgeS003G036082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dddeb408a102241c : q11EdgeS003G036082F04AtanP2 = N3.frac (41817207977055530870958712540685778857249281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanP2_exact : (q11EdgeS003G036082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G036082F04AtanP2 = N3.frac (41817207977055530870958712540685778857249281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dddeb408a102241c
  have hBridge2 : q11EdgeS003G036082F04AtanP1 = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ca5652d271f9681
  have hBridge3 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge10 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6466622609759713731841 : Int) * (6466622609759713731841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41817207977055530870958712540685778857249281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04AtanP1 * (q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (41817207977055530870958712540685778857249281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41817207977055530870958712540685778857249281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41817207977055530870958712540685778857249281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F04AtanP1 * (q11EdgeS003G036082F04AtanDown ^ 2)) = q11EdgeS003G036082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04AtanDown ^ 2) 1 q11EdgeS003G036082F04AtanP1 q11EdgeS003G036082F04AtanP2 q11EdgeS003G036082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60ea773b41288d2a : q11EdgeS003G036082F04AtanP3 = N3.frac (270416102581451556306059163681995914436779543664592636684524056321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanP3_exact : (q11EdgeS003G036082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G036082F04AtanP3 = N3.frac (270416102581451556306059163681995914436779543664592636684524056321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60ea773b41288d2a
  have hBridge2 : q11EdgeS003G036082F04AtanP2 = N3.frac (41817207977055530870958712540685778857249281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dddeb408a102241c
  have hBridge3 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge10 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41817207977055530870958712540685778857249281 : Int) * (6466622609759713731841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (270416102581451556306059163681995914436779543664592636684524056321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04AtanP2 * (q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (270416102581451556306059163681995914436779543664592636684524056321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270416102581451556306059163681995914436779543664592636684524056321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (270416102581451556306059163681995914436779543664592636684524056321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F04AtanP2 * (q11EdgeS003G036082F04AtanDown ^ 2)) = q11EdgeS003G036082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04AtanDown ^ 2) 2 q11EdgeS003G036082F04AtanP2 q11EdgeS003G036082F04AtanP3 q11EdgeS003G036082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c0e984168035a66 : q11EdgeS003G036082F04AtanP4 = N3.frac (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanP4_exact : (q11EdgeS003G036082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G036082F04AtanP4 = N3.frac (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c0e984168035a66
  have hBridge2 : q11EdgeS003G036082F04AtanP3 = N3.frac (270416102581451556306059163681995914436779543664592636684524056321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60ea773b41288d2a
  have hBridge3 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge10 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270416102581451556306059163681995914436779543664592636684524056321 : Int) * (6466622609759713731841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04AtanP3 * (q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F04AtanP3 * (q11EdgeS003G036082F04AtanDown ^ 2)) = q11EdgeS003G036082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04AtanDown ^ 2) 3 q11EdgeS003G036082F04AtanP3 q11EdgeS003G036082F04AtanP4 q11EdgeS003G036082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1e3aea6cd8c8563 : q11EdgeS003G036082F04AtanP5 = N3.frac (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanP5_exact : (q11EdgeS003G036082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G036082F04AtanP5 = N3.frac (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1e3aea6cd8c8563
  have hBridge2 : q11EdgeS003G036082F04AtanP4 = N3.frac (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c0e984168035a66
  have hBridge3 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge10 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1748678882996316724489051947065660010543492668550238571942302743842417609727565775016961 : Int) * (6466622609759713731841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04AtanP4 * (q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F04AtanP4 * (q11EdgeS003G036082F04AtanDown ^ 2)) = q11EdgeS003G036082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04AtanDown ^ 2) 4 q11EdgeS003G036082F04AtanP4 q11EdgeS003G036082F04AtanP5 q11EdgeS003G036082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f928d2de11a494af : q11EdgeS003G036082F04AtanP6 = N3.frac (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanP6_exact : (q11EdgeS003G036082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G036082F04AtanP6 = N3.frac (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f928d2de11a494af
  have hBridge2 : q11EdgeS003G036082F04AtanP5 = N3.frac (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1e3aea6cd8c8563
  have hBridge3 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80415313279 : Int) * (80415313279 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6466622609759713731841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F04AtanDown ^ 2) = (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanDown) := pow_two q11EdgeS003G036082F04AtanDown
  have hBridge10 : (q11EdgeS003G036082F04AtanDown ^ 2) = N3.frac (6466622609759713731841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11308046401993342754298410472489447320341087824342432223528493407535262621543552137176991459338173846380755201 : Int) * (6466622609759713731841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F04AtanP5 * (q11EdgeS003G036082F04AtanDown ^ 2)) = N3.frac (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F04AtanP5 * (q11EdgeS003G036082F04AtanDown ^ 2)) = q11EdgeS003G036082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F04AtanDown ^ 2) 5 q11EdgeS003G036082F04AtanP5 q11EdgeS003G036082F04AtanP6 q11EdgeS003G036082F04AtanP5_exact hBridge19
def q11EdgeS003G036082F04AtanSeries : QI := ⟨((1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Rat) / (6435 * 2 ^ 520)), ((1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G036082F04AtanShifted : QI := ⟨((1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Rat) / (6435 * 2 ^ 520)), ((1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G036082F04AtanPositive : QI := ⟨((630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651 : Rat) / (122737884521484375 * 2 ^ 520)), ((630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G036082F04AtanValue : QI := ⟨((1646836436715 : Rat) / 1099511627776), ((1646836436717 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_91ed9596a555956e : q11EdgeS003G036082F04AtanSeries.lo = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db2c7b1c07c836cd : q11EdgeS003G036082F04AtanSeries.hi = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanSeries_exact : atser q11EdgeS003G036082F04AtanRatio = q11EdgeS003G036082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082F04AtanRatio q11EdgeS003G036082F04AtanDown q11EdgeS003G036082F04AtanUp q11EdgeS003G036082F04AtanH0 q11EdgeS003G036082F04AtanP6 q11EdgeS003G036082F04AtanSeries
    q11EdgeS003G036082F04AtanDown_exact q11EdgeS003G036082F04AtanUp_exact q11EdgeS003G036082F04AtanH0_exact q11EdgeS003G036082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F04AtanDown = N3.frac (80415313279) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082F04AtanUp = N3.frac (628244635) (8589934592) := rfl
  have hBridge6 : q11EdgeS003G036082F04AtanH0 = N3.frac (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7fde402da1b3519
  have hBridge7 : q11EdgeS003G036082F04AtanP6 = N3.frac (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f928d2de11a494af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80415313279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80415313279 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (80415313279 : Int) * (1275941893758036789672011115956097800816176294322450578379186563152707916222618866642573581707258269464463616845354302438099 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (102605267112353063065482205547580000262995758598833172303357031529112325000225182466878477491798277407148241306316587926310244590216621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanH0) = N3.frac (102605267112353063065482205547580000262995758598833172303357031529112325000225182466878477491798277407148241306316587926310244590216621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80415313279 : Int) * (73124868535342131054321988379268895519421538205775297994756213891298423444661125564453851243402022508073073066144887994155580055041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5880359211755227352180777262457105702174602423677488155327901439300694373381222732258312154276237321728905477238298256854386891192086078189439 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanP6) = N3.frac (5880359211755227352180777262457105702174602423677488155327901439300694373381222732258312154276237321728905477238298256854386891192086078189439) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5880359211755227352180777262457105702174602423677488155327901439300694373381222732258312154276237321728905477238298256854386891192086078189439 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5880359211755227352180777262457105702174602423677488155327901439300694373381222732258312154276237321728905477238298256854386891192086078189439 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanP6) / (13 : Rat)) = N3.frac (5880359211755227352180777262457105702174602423677488155327901439300694373381222732258312154276237321728905477238298256854386891192086078189439) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((102605267112353063065482205547580000262995758598833172303357031529112325000225182466878477491798277407148241306316587926310244590216621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5880359211755227352180777262457105702174602423677488155327901439300694373381222732258312154276237321728905477238298256854386891192086078189439 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanH0) - ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanP6) / (13 : Rat))) = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((102605267112353063065482205547580000262995758598833172303357031529112325000225182466878477491798277407148241306316587926310244590216621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5880359211755227352180777262457105702174602423677488155327901439300694373381222732258312154276237321728905477238298256854386891192086078189439 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1612548036327534882359607227403811311621840211605716846758583723087990217286035069267991298912126998356048115323048430672529550459656662853147282973152968939153 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanH0) + ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanP6) / (13 : Rat))) = N3.frac (1612548036327534882359607227403811311621840211605716846758583723087990217286035069267991298912126998356048115323048430672529550459656662853147282973152968939153) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((628244635 : Int) * 1099511627776 - (80415313279 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G036082F04AtanUp - q11EdgeS003G036082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1612548036327534882359607227403811311621840211605716846758583723087990217286035069267991298912126998356048115323048430672529550459656662853147282973152968939153 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanH0) + ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F04AtanUp - q11EdgeS003G036082F04AtanDown)) = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082F04AtanSeries.lo = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91ed9596a555956e
  have hBridge52 : q11EdgeS003G036082F04AtanSeries.hi = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db2c7b1c07c836cd
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanH0) - ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanP6) / (13 : Rat))) = q11EdgeS003G036082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanH0) + ((q11EdgeS003G036082F04AtanDown * q11EdgeS003G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F04AtanUp - q11EdgeS003G036082F04AtanDown)) = q11EdgeS003G036082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_98079030c88c82ea : q11EdgeS003G036082F04AtanShifted.lo = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3031bb067291df47 : q11EdgeS003G036082F04AtanShifted.hi = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanShifted_exact : atanS q11EdgeS003G036082F04AtanReduced = q11EdgeS003G036082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082F04AtanReduced q11EdgeS003G036082F04AtanRatio q11EdgeS003G036082F04AtanIndex q11EdgeS003G036082F04AtanSeries q11EdgeS003G036082F04AtanShifted
    q11EdgeS003G036082F04AtanIndex_exact q11EdgeS003G036082F04AtanRatio_exact q11EdgeS003G036082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F04AtanSeries.lo = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91ed9596a555956e
  have hBridge5 : q11EdgeS003G036082F04AtanSeries.hi = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db2c7b1c07c836cd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G036082F04AtanSeries.lo) = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G036082F04AtanSeries.hi) = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G036082F04AtanShifted.lo = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98079030c88c82ea
  have hBridge17 : q11EdgeS003G036082F04AtanShifted.hi = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3031bb067291df47
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G036082F04AtanSeries.lo) = q11EdgeS003G036082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G036082F04AtanSeries.hi) = q11EdgeS003G036082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G036082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_35b20cdccaa6f346 : q11EdgeS003G036082F04AtanPositive.lo = N3.frac (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5af0e74dc9c59055 : q11EdgeS003G036082F04AtanPositive.hi = N3.frac (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F04AtanPositive_exact : atanP q11EdgeS003G036082F04AtanMagnitude = q11EdgeS003G036082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082F04AtanMagnitude q11EdgeS003G036082F04AtanReduced q11EdgeS003G036082F04AtanShifted q11EdgeS003G036082F04AtanPositive
    q11EdgeS003G036082F04AtanReduced_exact q11EdgeS003G036082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F04AtanMagnitude = N3.frac (557194422929690036149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (557194422929690036149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516442726498440036148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082F04AtanShifted.lo = N3.frac (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98079030c88c82ea
  have hBridge24 : q11EdgeS003G036082F04AtanShifted.hi = N3.frac (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3031bb067291df47
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1612548036347623334280890637412751889795559236783209075806632812443768892321224336407296490677601168129261686157461916974295802077988870576643503089098946221713 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F04AtanShifted.hi) = N3.frac (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1612548036327529060803987589728732652652350379071071693902184282374716442663610161580561651501622062627015381848099919056107084544382377010125002807935561394543 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F04AtanShifted.lo) = N3.frac (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082F04AtanPositive.lo = N3.frac (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b20cdccaa6f346
  have hBridge46 : q11EdgeS003G036082F04AtanPositive.hi = N3.frac (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5af0e74dc9c59055
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F04AtanShifted.hi) = q11EdgeS003G036082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F04AtanShifted.lo) = q11EdgeS003G036082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082F04AtanValue_exact : atanI q11EdgeS003G036082F04AtanArgument = q11EdgeS003G036082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082F04AtanArgument q11EdgeS003G036082F04AtanMagnitude q11EdgeS003G036082F04AtanPositive q11EdgeS003G036082F04AtanValue
    q11EdgeS003G036082F04AtanMagnitude_exact q11EdgeS003G036082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F04AtanArgument = N3.frac (557194422929690036149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (557194422929690036149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557194422929690036149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F04AtanPositive.lo = N3.frac (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b20cdccaa6f346
  have hBridge10 : q11EdgeS003G036082F04AtanPositive.hi = N3.frac (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5af0e74dc9c59055
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1646836436715 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59351460076456719098952929826179060903587785863956787338794867924423597908703083432168156772079036597004328055538830559070688083919376909658700995467469668587535535676850176 rfl
  have hInt13 : (630996600745578703058698166595013801834006867451074803741975410250593675352955428112591717494992835502134335631978211115218392736579672466549159258266963449614381604686593651 : Int) * 1099511627776 < ((1646836436715 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 361933911159776739571744584155532949986694045461785651067704731149548821688578531781308704110264828428314788191678150579815572833536073176304680505285221531412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G036082F04AtanPositive.lo) = N3.frac (1646836436715) 1099511627776 := root129_rdn_cert (1646836436715 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1646836436717 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59473549262605884425456025848879697457292762841114862747856780614368966754361669224202582152445732527839551650354187744700235936005601205487333145308560483696921888300204031 rfl
  have hInt17 : (630996600745961970911239908539162254992060841351247214617053050220612212405705969908825510088736901687909481783110854778078995533956628297508301948221889489014573573225513357 : Int) * 1099511627776 ≤ (1646836436717 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 361811821973627574245241488132832313432989068484627575658642818459603452842919945989274278729898132497479564596862793394186024981449848880476048355444130716303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G036082F04AtanPositive.hi) = N3.frac (1646836436717) 1099511627776 := root129_rup_cert (1646836436717 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082F04AtanValue.lo = N3.frac (1646836436715) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082F04AtanValue.hi = N3.frac (1646836436717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646836436715 : Int) * 1099511627776 = (1646836436715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082F04AtanPositive.lo) = q11EdgeS003G036082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646836436717 : Int) * 1099511627776 = (1646836436717 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082F04AtanPositive.hi) = q11EdgeS003G036082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082F04 : EV := ⟨⟨((7650573342355 : Rat) / 1099511627776), ((7650573343133 : Rat) / 1099511627776)⟩, ⟨((2107420635729 : Rat) / 1099511627776), ((4214841271687 : Rat) / 2199023255552)⟩, ⟨((1646836436715 : Rat) / 1099511627776), ((1646836436717 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082F04AtU_exact : edge q11EdgeS003G036082F04U q11EdgeS003G036082Y = q11EdgeS003G036082F04 := by
  refine q11Edge082_exact q11EdgeS003G036082F04U q11EdgeS003G036082Y q11EdgeS003G036082F04LogArgument q11EdgeS003G036082F04AtanArgument q11EdgeS003G036082F04LogValue q11EdgeS003G036082F04AtanValue q11EdgeS003G036082F04
    q11EdgeS003G036082F04LogArgument_exact q11EdgeS003G036082F04AtanArgument_exact q11EdgeS003G036082F04LogValue_exact q11EdgeS003G036082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F04U = N3.frac (557194422929690036149) (82178501983928005000) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (82178501983928005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82178501983928004999 rfl
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (557194422929690036149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557194422929690036149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082F04LogValue.lo = N3.frac (2107420635729) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G036082F04LogValue.hi = N3.frac (4214841271687) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2107420635729 : Int) * (1099511627776 : Int) = (2107420635729 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.lo) = N3.frac (2107420635729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4214841271687 : Int) * (2199023255552 : Int) = (4214841271687 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.hi) = N3.frac (4214841271687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082F04AtanValue.lo = N3.frac (1646836436715) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082F04AtanValue.hi = N3.frac (1646836436717) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2107420635729 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1007909007953 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.lo) - (1 : Rat)) = N3.frac (1007909007953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (557194422929690036149 : Int) * (1007909007953 : Int) * (90356218484541926167942266880000 : Int) = (561601278052008200204727298492997 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.lo) - (1 : Rat))) = N3.frac (561601278052008200204727298492997) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1646836436715 : Int) * (1129452731056774077099278336 : Int) = (838892231761639149666796875 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.lo) = N3.frac (838892231761639149666796875) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((561601278052008200204727298492997 : Int) * 1129452731056774077099278336 + (838892231761639149666796875 : Int) * 90356218484541926167942266880000) * (90356218484541926167942266880000 : Int) = (628712656592939332178071048492997 : Int) * 90356218484541926167942266880000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.lo)) = N3.frac (628712656592939332178071048492997) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4214841271687 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2015818016135 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.hi) - (1 : Rat)) = N3.frac (2015818016135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (557194422929690036149 : Int) * (2015818016135 : Int) * (36142487393816770467176906752000 : Int) = (224640511246322784652070723052823 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.hi) - (1 : Rat))) = N3.frac (224640511246322784652070723052823) (36142487393816770467176906752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (1646836436717 : Int) * (1129452731056774077099278336 : Int) = (838892231762657942077578125 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.hi) = N3.frac (838892231762657942077578125) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((224640511246322784652070723052823 : Int) * 1129452731056774077099278336 + (838892231762657942077578125 : Int) * 36142487393816770467176906752000) * (36142487393816770467176906752000 : Int) = (251485062662727838798553223052823 : Int) * 36142487393816770467176906752000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.hi)) = N3.frac (251485062662727838798553223052823) (36142487393816770467176906752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90356218484541926167942266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7650573342355 : Int) * 90356218484541926167942266880000 ≤ (628712656592939332178071048492997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35466367721568243517145504284672 rfl
  have hInt80 : (628712656592939332178071048492997 : Int) * 1099511627776 < ((7650573342355 : Int)+1) * 90356218484541926167942266880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54889850762973682650796762595327 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.lo))) = N3.frac (7650573342355) 1099511627776 := root129_rdn_cert (7650573342355 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36142487393816770467176906752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7650573343133 : Int)-1) * 36142487393816770467176906752000 < (251485062662727838798553223052823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26311423350669468865361134747647 rfl
  have hInt84 : (251485062662727838798553223052823 : Int) * 1099511627776 ≤ (7650573343133 : Int) * 36142487393816770467176906752000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9831064043147301601815772004352 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.hi))) = N3.frac (7650573343133) 1099511627776 := root129_rup_cert (7650573343133 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082F04.g.lo = N3.frac (7650573342355) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7650573342355 : Int) * 1099511627776 = (7650573342355 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.lo))) = q11EdgeS003G036082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082F04.g.hi = N3.frac (7650573343133) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7650573343133 : Int) * 1099511627776 = (7650573343133 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F04AtanValue.hi))) = q11EdgeS003G036082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082F04.l.lo = N3.frac (2107420635729) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2107420635729 : Int) * 1099511627776 = (2107420635729 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.lo) = q11EdgeS003G036082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082F04.l.hi = N3.frac (4214841271687) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4214841271687 : Int) * 2199023255552 = (4214841271687 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F04LogValue.hi) = q11EdgeS003G036082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082F04.a.lo = N3.frac (1646836436715) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1646836436715 : Int) * 1099511627776 = (1646836436715 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082F04AtanValue.lo = q11EdgeS003G036082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082F04.a.hi = N3.frac (1646836436717) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1646836436717 : Int) * 1099511627776 = (1646836436717 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082F04AtanValue.hi = q11EdgeS003G036082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082F04_exact : edge (q11EdgeS003G036082X + frequencyEdge 4) q11EdgeS003G036082Y = q11EdgeS003G036082F04 := by
  rw [q11EdgeS003G036082F04U_exact]
  exact q11EdgeS003G036082F04AtU_exact

end Li2Lean.P0.Q11Data
end
