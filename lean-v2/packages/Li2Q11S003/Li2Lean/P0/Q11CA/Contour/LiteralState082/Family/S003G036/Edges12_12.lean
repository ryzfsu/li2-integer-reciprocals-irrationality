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
def q11EdgeS003G036082F03U : Rat := ((475015920945762031149 : Rat) / 82178501983928005000)
def q11EdgeS003G036082F03LogArgument : Rat := ((227300825913975197535064166223082046260201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082F03AtanArgument : Rat := ((475015920945762031149 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082F03U_exact : q11EdgeS003G036082X + frequencyEdge 3 = q11EdgeS003G036082F03U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 2 + (7 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (475015920945762031149 : Int) * 82178501983928005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G036082X + frequencyEdge 3) = N3.frac (475015920945762031149) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082F03U = N3.frac (475015920945762031149) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (475015920945762031149 : Int) * 82178501983928005000 = (475015920945762031149 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X + frequencyEdge 3) = q11EdgeS003G036082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082F03LogArgument_exact : q11EdgeS003G036082F03U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082F03LogArgument := by
  have hBridge1 : q11EdgeS003G036082F03U = N3.frac (475015920945762031149) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (475015920945762031149 : Int) * (475015920945762031149 : Int) * (6753306188322459053755329023280025000000 : Int) = (225640125151950443549087603723082046260201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082F03U * q11EdgeS003G036082F03U) = N3.frac (225640125151950443549087603723082046260201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03U ^ 2) = (q11EdgeS003G036082F03U * q11EdgeS003G036082F03U) := pow_two q11EdgeS003G036082F03U
  have hBridge8 : (q11EdgeS003G036082F03U ^ 2) = N3.frac (225640125151950443549087603723082046260201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((225640125151950443549087603723082046260201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (227300825913975197535064166223082046260201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082F03U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (227300825913975197535064166223082046260201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082F03LogArgument = N3.frac (227300825913975197535064166223082046260201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227300825913975197535064166223082046260201 : Int) * 6753306188322459053755329023280025000000 = (227300825913975197535064166223082046260201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082F03U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082F03AtanArgument_exact : q11EdgeS003G036082F03U / q11EdgeS003G036082Y = q11EdgeS003G036082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G036082F03U = N3.frac (475015920945762031149) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (475015920945762031149 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (475015920945762031149 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082F03U / q11EdgeS003G036082Y) = N3.frac (475015920945762031149) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082F03AtanArgument = N3.frac (475015920945762031149) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (475015920945762031149 : Int) * 40751696431250000000 = (475015920945762031149 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082F03U / q11EdgeS003G036082Y) = q11EdgeS003G036082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082F03LogK : Int := 5
def q11EdgeS003G036082F03LogDown : Rat := ((289117533377 : Rat) / 274877906944)
def q11EdgeS003G036082F03LogUp : Rat := ((1156470133509 : Rat) / 1099511627776)
def q11EdgeS003G036082F03LogY : Rat := ((14239626433 : Rat) / 563995440321)
theorem q11EdgeS003G036082F03LogK_exact : logRed q11EdgeS003G036082F03LogArgument = q11EdgeS003G036082F03LogK := by
  have hBridge1 : q11EdgeS003G036082F03LogArgument = N3.frac (227300825913975197535064166223082046260201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1246985239853326733056066549626524779801 : Int) * 227300825913975197535064166223082046260201 + (-41970668442564003038356615125405946947483 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082F03LogArgument.num = (227300825913975197535064166223082046260201 : Int) ∧ q11EdgeS003G036082F03LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (1246985239853326733056066549626524779801) (-41970668442564003038356615125405946947483) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 227300825913975197535064166223082046260201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (227300825913975197535064166223082046260201 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 227300825913975197535064166223082046260201 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (227300825913975197535064166223082046260201 : Int) * 1 * (216105798026318689720170528744960800000000 : Int) = (227300825913975197535064166223082046260201 : Int) * 6753306188322459053755329023280025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082F03LogArgument / pow2z (5 : Int)) = N3.frac (227300825913975197535064166223082046260201) (216105798026318689720170528744960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (216105798026318689720170528744960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216105798026318689720170528744960799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (227300825913975197535064166223082046260201 : Int) * 3 ≤ (4 : Int) * 216105798026318689720170528744960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182520714363349166275489616310597061219397 rfl
  have hBridge42 : (q11EdgeS003G036082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (216105798026318689720170528744960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216105798026318689720170528744960799999999 rfl
  have hInt45 : (2 : Int) * 216105798026318689720170528744960800000000 ≤ (227300825913975197535064166223082046260201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249690881689288213164851441179324538780603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G036082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 227300825913975197535064166223082046260201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G036082F03LogDown_exact : rdn (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK) = q11EdgeS003G036082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogArgument = N3.frac (227300825913975197535064166223082046260201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216105798026318689720170528744960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227300825913975197535064166223082046260201 : Int) * 1 * (216105798026318689720170528744960800000000 : Int) = (227300825913975197535064166223082046260201 : Int) * 6753306188322459053755329023280025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK) = N3.frac (227300825913975197535064166223082046260201) (216105798026318689720170528744960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (216105798026318689720170528744960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156470133508 : Int) * 216105798026318689720170528744960800000000 ≤ (227300825913975197535064166223082046260201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154414390228305702337410568928048354942976 rfl
  have hInt18 : (227300825913975197535064166223082046260201 : Int) * 1099511627776 < ((1156470133508 : Int)+1) * 216105798026318689720170528744960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61691407798012987382759959816912445057023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK)) = N3.frac (1156470133508) 1099511627776 := root129_rdn_cert (1156470133508 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F03LogDown = N3.frac (289117533377) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156470133508 : Int) * 274877906944 = (289117533377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK)) = q11EdgeS003G036082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F03LogUp_exact : rup (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK) = q11EdgeS003G036082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogArgument = N3.frac (227300825913975197535064166223082046260201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216105798026318689720170528744960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227300825913975197535064166223082046260201 : Int) * 1 * (216105798026318689720170528744960800000000 : Int) = (227300825913975197535064166223082046260201 : Int) * 6753306188322459053755329023280025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK) = N3.frac (227300825913975197535064166223082046260201) (216105798026318689720170528744960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (216105798026318689720170528744960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156470133509 : Int)-1) * 216105798026318689720170528744960800000000 < (227300825913975197535064166223082046260201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154414390228305702337410568928048354942975 rfl
  have hInt18 : (227300825913975197535064166223082046260201 : Int) * 1099511627776 ≤ (1156470133509 : Int) * 216105798026318689720170528744960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61691407798012987382759959816912445057024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK)) = N3.frac (1156470133509) 1099511627776 := root129_rup_cert (1156470133509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082F03LogUp = N3.frac (1156470133509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156470133509 : Int) * 1099511627776 = (1156470133509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082F03LogArgument / pow2z q11EdgeS003G036082F03LogK)) = q11EdgeS003G036082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082F03LogY_exact : logCoordinate q11EdgeS003G036082F03LogDown = q11EdgeS003G036082F03LogY := by
  have hBridge1 : q11EdgeS003G036082F03LogDown = N3.frac (289117533377) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((289117533377 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (14239626433 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082F03LogDown - (1 : Rat)) = N3.frac (14239626433) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((289117533377 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (563995440321 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082F03LogDown + (1 : Rat)) = N3.frac (563995440321) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14239626433 : Int) * 274877906944 * (563995440321 : Int) = (14239626433 : Int) * 274877906944 * (563995440321 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082F03LogDown - (1 : Rat)) / (q11EdgeS003G036082F03LogDown + (1 : Rat))) = N3.frac (14239626433) (563995440321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082F03LogDown = ((q11EdgeS003G036082F03LogDown - (1 : Rat)) / (q11EdgeS003G036082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082F03LogDown = N3.frac (14239626433) (563995440321) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt23 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14239626433 : Int) * 563995440321 = (14239626433 : Int) * 563995440321 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082F03LogDown = q11EdgeS003G036082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082F03LogH0 : Rat := ((418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324 : Rat) / 417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795)
def q11EdgeS003G036082F03LogH1 : Rat := ((438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361 : Rat) / 1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995)
def q11EdgeS003G036082F03LogH2 : Rat := ((826458069428874438688524402909641428152215821842422708747056618305477664 : Rat) / 4130408751139045021761127339406159215473823425805016785383895681836033195)
def q11EdgeS003G036082F03LogH3 : Rat := ((371183943675761179572714131102960470130245254845 : Rat) / 2596999356694596539485926123902770299871380730479)
def q11EdgeS003G036082F03LogH4 : Rat := ((129660160236304738116476 : Rat) / 1166333141243888466137817)
def q11EdgeS003G036082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F03LogP1 : Rat := ((202766960951392303489 : Rat) / 318090856702878672583041)
def q11EdgeS003G036082F03LogP2 : Rat := ((41114440453463451196871162018105481573121 : Rat) / 101181793117971293746204913918289751943040807681)
def q11EdgeS003G036082F03LogP3 : Rat := ((8336650141965767679979845576341702319879262919789231576919169 : Rat) / 32185003255628922247489303943424617263432390330948182743251135183137921)
def q11EdgeS003G036082F03LogP4 : Rat := ((1690397213801391918482476728424507572597104681167853393209646936198624080869680641 : Rat) / 10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761)
def q11EdgeS003G036082F03LogP5 : Rat := ((342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449 : Rat) / 3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201)
def q11EdgeS003G036082F03LogP6 : Rat := ((69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561 : Rat) / 1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241)
theorem q11EdgeS003G036082F03LogH6_exact : hsum (q11EdgeS003G036082F03LogY ^ 2) 6 0 = q11EdgeS003G036082F03LogH6 := by
  have hBridge1 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt2 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge6 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge8 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082F03LogH5_exact : hsum (q11EdgeS003G036082F03LogY ^ 2) 5 1 = q11EdgeS003G036082F03LogH5 := by
  have hBridge1 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt2 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge6 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge8 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202766960951392303489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 318090856702878672583041 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH6)) = q11EdgeS003G036082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 5 0 q11EdgeS003G036082F03LogH6 q11EdgeS003G036082F03LogH5 q11EdgeS003G036082F03LogH6_exact hBridge32
theorem q11EdgeS003G036082F03LogH4_exact : hsum (q11EdgeS003G036082F03LogY ^ 2) 4 2 = q11EdgeS003G036082F03LogH4 := by
  have hBridge1 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt2 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge6 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge8 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogH4 = N3.frac (129660160236304738116476) (1166333141243888466137817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3498999423731665398413451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202766960951392303489 : Int) * (1 : Int) * (3498999423731665398413451 : Int) = (202766960951392303489 : Int) * 318090856702878672583041 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH5) = N3.frac (202766960951392303489) (3498999423731665398413451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3498999423731665398413451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1166333141243888466137817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3498999423731665398413451 + (202766960951392303489 : Int) * 9) * (1166333141243888466137817 : Int) = (129660160236304738116476 : Int) * 9 * 3498999423731665398413451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH5)) = N3.frac (129660160236304738116476) (1166333141243888466137817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1166333141243888466137817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1166333141243888466137817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129660160236304738116476 : Int) * 1166333141243888466137817 = (129660160236304738116476 : Int) * 1166333141243888466137817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH5)) = q11EdgeS003G036082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 4 1 q11EdgeS003G036082F03LogH5 q11EdgeS003G036082F03LogH4 q11EdgeS003G036082F03LogH5_exact hBridge32
theorem q11EdgeS003G036082F03LogH3_exact : hsum (q11EdgeS003G036082F03LogY ^ 2) 3 3 = q11EdgeS003G036082F03LogH3 := by
  have hBridge1 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt2 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge6 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge8 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogH3 = N3.frac (371183943675761179572714131102960470130245254845) (2596999356694596539485926123902770299871380730479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F03LogH4 = N3.frac (129660160236304738116476) (1166333141243888466137817) := rfl
  have hInt19 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1166333141243888466137817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (370999908099228077069418017700395757124482961497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202766960951392303489 : Int) * (129660160236304738116476 : Int) * (370999908099228077069418017700395757124482961497 : Int) = (26290796647586071899444771794959000823184764 : Int) * 318090856702878672583041 * 1166333141243888466137817 := rfl
  have hBridge23 : ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH4) = N3.frac (26290796647586071899444771794959000823184764) (370999908099228077069418017700395757124482961497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (370999908099228077069418017700395757124482961497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2596999356694596539485926123902770299871380730479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 370999908099228077069418017700395757124482961497 + (26290796647586071899444771794959000823184764 : Int) * 7) * (2596999356694596539485926123902770299871380730479 : Int) = (371183943675761179572714131102960470130245254845 : Int) * 7 * 370999908099228077069418017700395757124482961497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH4)) = N3.frac (371183943675761179572714131102960470130245254845) (2596999356694596539485926123902770299871380730479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2596999356694596539485926123902770299871380730479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2596999356694596539485926123902770299871380730479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371183943675761179572714131102960470130245254845 : Int) * 2596999356694596539485926123902770299871380730479 = (371183943675761179572714131102960470130245254845 : Int) * 2596999356694596539485926123902770299871380730479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH4)) = q11EdgeS003G036082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 3 2 q11EdgeS003G036082F03LogH4 q11EdgeS003G036082F03LogH3 q11EdgeS003G036082F03LogH4_exact hBridge32
theorem q11EdgeS003G036082F03LogH2_exact : hsum (q11EdgeS003G036082F03LogY ^ 2) 2 4 = q11EdgeS003G036082F03LogH2 := by
  have hBridge1 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt2 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge6 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge8 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogH2 = N3.frac (826458069428874438688524402909641428152215821842422708747056618305477664) (4130408751139045021761127339406159215473823425805016785383895681836033195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F03LogH3 = N3.frac (371183943675761179572714131102960470130245254845) (2596999356694596539485926123902770299871380730479) := rfl
  have hInt19 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2596999356694596539485926123902770299871380730479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826081750227809004352225467881231843094764685161003357076779136367206639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202766960951392303489 : Int) * (371183943675761179572714131102960470130245254845 : Int) * (826081750227809004352225467881231843094764685161003357076779136367206639 : Int) = (75263840213086867259787005681917011490227336283870334055496387654205 : Int) * 318090856702878672583041 * 2596999356694596539485926123902770299871380730479 := rfl
  have hBridge23 : ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH3) = N3.frac (75263840213086867259787005681917011490227336283870334055496387654205) (826081750227809004352225467881231843094764685161003357076779136367206639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826081750227809004352225467881231843094764685161003357076779136367206639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4130408751139045021761127339406159215473823425805016785383895681836033195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 826081750227809004352225467881231843094764685161003357076779136367206639 + (75263840213086867259787005681917011490227336283870334055496387654205 : Int) * 5) * (4130408751139045021761127339406159215473823425805016785383895681836033195 : Int) = (826458069428874438688524402909641428152215821842422708747056618305477664 : Int) * 5 * 826081750227809004352225467881231843094764685161003357076779136367206639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH3)) = N3.frac (826458069428874438688524402909641428152215821842422708747056618305477664) (4130408751139045021761127339406159215473823425805016785383895681836033195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4130408751139045021761127339406159215473823425805016785383895681836033195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4130408751139045021761127339406159215473823425805016785383895681836033195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (826458069428874438688524402909641428152215821842422708747056618305477664 : Int) * 4130408751139045021761127339406159215473823425805016785383895681836033195 = (826458069428874438688524402909641428152215821842422708747056618305477664 : Int) * 4130408751139045021761127339406159215473823425805016785383895681836033195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH3)) = q11EdgeS003G036082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 2 3 q11EdgeS003G036082F03LogH3 q11EdgeS003G036082F03LogH2 q11EdgeS003G036082F03LogH3_exact hBridge32
theorem q11EdgeS003G036082F03LogH1_exact : hsum (q11EdgeS003G036082F03LogY ^ 2) 1 5 = q11EdgeS003G036082F03LogH1 := by
  have hBridge1 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt2 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge6 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge8 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogH1 = N3.frac (438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361) (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F03LogH2 = N3.frac (826458069428874438688524402909641428152215821842422708747056618305477664) (4130408751139045021761127339406159215473823425805016785383895681836033195) := rfl
  have hInt19 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4130408751139045021761127339406159215473823425805016785383895681836033195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202766960951392303489 : Int) * (826458069428874438688524402909641428152215821842422708747056618305477664 : Int) * (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) = (167578391091847652565587222936230278951075311715649955349739860296987202415532478619398769696 : Int) * 318090856702878672583041 * 4130408751139045021761127339406159215473823425805016785383895681836033195 := rfl
  have hBridge23 : ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH2) = N3.frac (167578391091847652565587222936230278951075311715649955349739860296987202415532478619398769696) (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 + (167578391091847652565587222936230278951075311715649955349739860296987202415532478619398769696 : Int) * 3) * (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) = (438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361 : Int) * 3 * 1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH2)) = N3.frac (438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361) (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361 : Int) * 1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 = (438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361 : Int) * 1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH2)) = q11EdgeS003G036082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 1 4 q11EdgeS003G036082F03LogH2 q11EdgeS003G036082F03LogH1 q11EdgeS003G036082F03LogH2_exact hBridge32
theorem q11EdgeS003G036082F03LogH0_exact : hsum (q11EdgeS003G036082F03LogY ^ 2) 0 6 = q11EdgeS003G036082F03LogH0 := by
  have hBridge1 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt2 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge6 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge8 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082F03LogH0 = N3.frac (418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324) (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082F03LogH1 = N3.frac (438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361) (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995) := rfl
  have hInt19 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202766960951392303489 : Int) * (438115997785387189726073495167349547145511356043275521221525032894647603617222991172912622118361 : Int) * (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) = (88835449415129881212120296448899496422646010511981659573324036387581498951864590626541916937936873611070482591261529 : Int) * 318090856702878672583041 * 1313845258182886026220523723833239950599680842194679613798525879103051849244422376082879670045995 := rfl
  have hBridge23 : ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH1) = N3.frac (88835449415129881212120296448899496422646010511981659573324036387581498951864590626541916937936873611070482591261529) (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 + (88835449415129881212120296448899496422646010511981659573324036387581498951864590626541916937936873611070482591261529 : Int) * 1) * (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) = (418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324 : Int) * 1 * 417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH1)) = N3.frac (418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324) (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324 : Int) * 417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 = (418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324 : Int) * 417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082F03LogY ^ 2) * q11EdgeS003G036082F03LogH1)) = q11EdgeS003G036082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 0 5 q11EdgeS003G036082F03LogH1 q11EdgeS003G036082F03LogH0 q11EdgeS003G036082F03LogH1_exact hBridge32
theorem q11EdgeS003G036082F03LogP0_exact : (q11EdgeS003G036082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F03LogP0 := by
  have hBridge1 : q11EdgeS003G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082F03LogP1_exact : (q11EdgeS003G036082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F03LogP1 := by
  have hBridge1 : q11EdgeS003G036082F03LogP1 = N3.frac (202766960951392303489) (318090856702878672583041) := rfl
  have hBridge2 : q11EdgeS003G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt4 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge8 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge10 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (202766960951392303489 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 1 * 318090856702878672583041 := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogP0 * (q11EdgeS003G036082F03LogY ^ 2)) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202766960951392303489 : Int) * 318090856702878672583041 = (202766960951392303489 : Int) * 318090856702878672583041 := rfl
  have hBridge19 : (q11EdgeS003G036082F03LogP0 * (q11EdgeS003G036082F03LogY ^ 2)) = q11EdgeS003G036082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 0 q11EdgeS003G036082F03LogP0 q11EdgeS003G036082F03LogP1 q11EdgeS003G036082F03LogP0_exact hBridge19
theorem q11EdgeS003G036082F03LogP2_exact : (q11EdgeS003G036082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F03LogP2 := by
  have hBridge1 : q11EdgeS003G036082F03LogP2 = N3.frac (41114440453463451196871162018105481573121) (101181793117971293746204913918289751943040807681) := rfl
  have hBridge2 : q11EdgeS003G036082F03LogP1 = N3.frac (202766960951392303489) (318090856702878672583041) := rfl
  have hBridge3 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt4 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge8 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge10 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge9.trans hBridge8
  have hInt11 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101181793117971293746204913918289751943040807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202766960951392303489 : Int) * (202766960951392303489 : Int) * (101181793117971293746204913918289751943040807681 : Int) = (41114440453463451196871162018105481573121 : Int) * 318090856702878672583041 * 318090856702878672583041 := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogP1 * (q11EdgeS003G036082F03LogY ^ 2)) = N3.frac (41114440453463451196871162018105481573121) (101181793117971293746204913918289751943040807681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101181793117971293746204913918289751943040807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101181793117971293746204913918289751943040807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41114440453463451196871162018105481573121 : Int) * 101181793117971293746204913918289751943040807681 = (41114440453463451196871162018105481573121 : Int) * 101181793117971293746204913918289751943040807681 := rfl
  have hBridge19 : (q11EdgeS003G036082F03LogP1 * (q11EdgeS003G036082F03LogY ^ 2)) = q11EdgeS003G036082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 1 q11EdgeS003G036082F03LogP1 q11EdgeS003G036082F03LogP2 q11EdgeS003G036082F03LogP1_exact hBridge19
theorem q11EdgeS003G036082F03LogP3_exact : (q11EdgeS003G036082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F03LogP3 := by
  have hBridge1 : q11EdgeS003G036082F03LogP3 = N3.frac (8336650141965767679979845576341702319879262919789231576919169) (32185003255628922247489303943424617263432390330948182743251135183137921) := rfl
  have hBridge2 : q11EdgeS003G036082F03LogP2 = N3.frac (41114440453463451196871162018105481573121) (101181793117971293746204913918289751943040807681) := rfl
  have hBridge3 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt4 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge8 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge10 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge9.trans hBridge8
  have hInt11 : (101181793117971293746204913918289751943040807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32185003255628922247489303943424617263432390330948182743251135183137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41114440453463451196871162018105481573121 : Int) * (202766960951392303489 : Int) * (32185003255628922247489303943424617263432390330948182743251135183137921 : Int) = (8336650141965767679979845576341702319879262919789231576919169 : Int) * 101181793117971293746204913918289751943040807681 * 318090856702878672583041 := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogP2 * (q11EdgeS003G036082F03LogY ^ 2)) = N3.frac (8336650141965767679979845576341702319879262919789231576919169) (32185003255628922247489303943424617263432390330948182743251135183137921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32185003255628922247489303943424617263432390330948182743251135183137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32185003255628922247489303943424617263432390330948182743251135183137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8336650141965767679979845576341702319879262919789231576919169 : Int) * 32185003255628922247489303943424617263432390330948182743251135183137921 = (8336650141965767679979845576341702319879262919789231576919169 : Int) * 32185003255628922247489303943424617263432390330948182743251135183137921 := rfl
  have hBridge19 : (q11EdgeS003G036082F03LogP2 * (q11EdgeS003G036082F03LogY ^ 2)) = q11EdgeS003G036082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 2 q11EdgeS003G036082F03LogP2 q11EdgeS003G036082F03LogP3 q11EdgeS003G036082F03LogP2_exact hBridge19
theorem q11EdgeS003G036082F03LogP4_exact : (q11EdgeS003G036082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F03LogP4 := by
  have hBridge1 : q11EdgeS003G036082F03LogP4 = N3.frac (1690397213801391918482476728424507572597104681167853393209646936198624080869680641) (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761) := rfl
  have hBridge2 : q11EdgeS003G036082F03LogP3 = N3.frac (8336650141965767679979845576341702319879262919789231576919169) (32185003255628922247489303943424617263432390330948182743251135183137921) := rfl
  have hBridge3 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt4 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge8 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge10 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge9.trans hBridge8
  have hInt11 : (32185003255628922247489303943424617263432390330948182743251135183137921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8336650141965767679979845576341702319879262919789231576919169 : Int) * (202766960951392303489 : Int) * (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 : Int) = (1690397213801391918482476728424507572597104681167853393209646936198624080869680641 : Int) * 32185003255628922247489303943424617263432390330948182743251135183137921 * 318090856702878672583041 := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogP3 * (q11EdgeS003G036082F03LogY ^ 2)) = N3.frac (1690397213801391918482476728424507572597104681167853393209646936198624080869680641) (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1690397213801391918482476728424507572597104681167853393209646936198624080869680641 : Int) * 10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 = (1690397213801391918482476728424507572597104681167853393209646936198624080869680641 : Int) * 10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 := rfl
  have hBridge19 : (q11EdgeS003G036082F03LogP3 * (q11EdgeS003G036082F03LogY ^ 2)) = q11EdgeS003G036082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 3 q11EdgeS003G036082F03LogP3 q11EdgeS003G036082F03LogP4 q11EdgeS003G036082F03LogP3_exact hBridge19
theorem q11EdgeS003G036082F03LogP5_exact : (q11EdgeS003G036082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F03LogP5 := by
  have hBridge1 : q11EdgeS003G036082F03LogP5 = N3.frac (342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449) (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201) := rfl
  have hBridge2 : q11EdgeS003G036082F03LogP4 = N3.frac (1690397213801391918482476728424507572597104681167853393209646936198624080869680641) (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761) := rfl
  have hBridge3 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt4 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge8 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge10 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge9.trans hBridge8
  have hInt11 : (10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1690397213801391918482476728424507572597104681167853393209646936198624080869680641 : Int) * (202766960951392303489 : Int) * (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 : Int) = (342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449 : Int) * 10237755258567943061458626419479791822854655913205295691936565291712092331774719813632828597761 * 318090856702878672583041 := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogP4 * (q11EdgeS003G036082F03LogY ^ 2)) = N3.frac (342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449) (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449 : Int) * 3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 = (342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449 : Int) * 3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 := rfl
  have hBridge19 : (q11EdgeS003G036082F03LogP4 * (q11EdgeS003G036082F03LogY ^ 2)) = q11EdgeS003G036082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 4 q11EdgeS003G036082F03LogP4 q11EdgeS003G036082F03LogP5 q11EdgeS003G036082F03LogP4_exact hBridge19
theorem q11EdgeS003G036082F03LogP6_exact : (q11EdgeS003G036082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F03LogP6 := by
  have hBridge1 : q11EdgeS003G036082F03LogP6 = N3.frac (69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561) (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241) := rfl
  have hBridge2 : q11EdgeS003G036082F03LogP5 = N3.frac (342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449) (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201) := rfl
  have hBridge3 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hInt4 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge8 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge10 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge9.trans hBridge8
  have hInt11 : (3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (342756705843209182129153498972895437930123162335858199015153710349479830787159681277412243460780056449 : Int) * (202766960951392303489 : Int) * (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 : Int) = (69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561 : Int) * 3256536340912278168950918590876907866797607876541391311860901288947412081367531653422935409351670648674171871859171201 * 318090856702878672583041 := rfl
  have hBridge15 : (q11EdgeS003G036082F03LogP5 * (q11EdgeS003G036082F03LogY ^ 2)) = N3.frac (69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561) (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561 : Int) * 1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 = (69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561 : Int) * 1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 := rfl
  have hBridge19 : (q11EdgeS003G036082F03LogP5 * (q11EdgeS003G036082F03LogY ^ 2)) = q11EdgeS003G036082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03LogY ^ 2) 5 q11EdgeS003G036082F03LogP5 q11EdgeS003G036082F03LogP6 q11EdgeS003G036082F03LogP5_exact hBridge19
def q11EdgeS003G036082F03LogPositive : QI := ⟨((3866149156159 : Rat) / 1099511627776), ((3866149156161 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082F03LogPositive_exact : logPos q11EdgeS003G036082F03LogArgument q11EdgeS003G036082F03LogK = q11EdgeS003G036082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082F03LogArgument q11EdgeS003G036082F03LogK q11EdgeS003G036082F03LogDown q11EdgeS003G036082F03LogUp q11EdgeS003G036082F03LogY q11EdgeS003G036082F03LogH0 q11EdgeS003G036082F03LogP6 q11EdgeS003G036082F03LogPositive
    q11EdgeS003G036082F03LogDown_exact q11EdgeS003G036082F03LogUp_exact q11EdgeS003G036082F03LogY_exact q11EdgeS003G036082F03LogH0_exact q11EdgeS003G036082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F03LogDown = N3.frac (289117533377) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G036082F03LogUp = N3.frac (1156470133509) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082F03LogY = N3.frac (14239626433) (563995440321) := rfl
  have hBridge7 : q11EdgeS003G036082F03LogH0 = N3.frac (418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324) (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795) := rfl
  have hBridge8 : q11EdgeS003G036082F03LogP6 = N3.frac (69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561) (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (289117533377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289117533376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (563995440321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563995440320 rfl
  have hInt15 : (0 : Int) * 563995440321 ≤ (14239626433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14239626433 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G036082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14239626433 : Int) * (418010999199824161563246672792318742402115656833323866681722322784638798607785093446569919450402336786796460704518232324 : Int) * (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 : Int) = (5952320473490557979948069923192803883670484022166955607250821185490300803012780216225152098188629947394235167238903623531265420292 : Int) * 563995440321 * 417922163750409031682034552495869842905693010822811885022148998748251217108833228855943377533464399913185390221926970795 := rfl
  have hBridge21 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0) = N3.frac (5952320473490557979948069923192803883670484022166955607250821185490300803012780216225152098188629947394235167238903623531265420292) (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5952320473490557979948069923192803883670484022166955607250821185490300803012780216225152098188629947394235167238903623531265420292 : Int) * (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 : Int) = (11904640946981115959896139846385607767340968044333911214501642370980601606025560432450304196377259894788470334477807247062530840584 : Int) * 1 * 235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) = N3.frac (11904640946981115959896139846385607767340968044333911214501642370980601606025560432450304196377259894788470334477807247062530840584) (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (584228457839666276648675869306275182469937747253807453816253341653839289023029553889950782572523717715551114963356526658892425709073172781064484513959361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14239626433 : Int) * (69499735589537854412887152214028211236446952320707763641562929604978642576823491032731586527506551605994940173805559650561 : Int) * (584228457839666276648675869306275182469937747253807453816253341653839289023029553889950782572523717715551114963356526658892425709073172781064484513959361 : Int) = (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913 : Int) * 563995440321 * 1035874434564844324190565869186998282221769911225912238426494216192483126504076824241951534201867439277082926336093971442404323120168108202241 := rfl
  have hBridge31 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) = N3.frac (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913) (584228457839666276648675869306275182469937747253807453816253341653839289023029553889950782572523717715551114963356526658892425709073172781064484513959361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (563995440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14239626433 : Int) * (14239626433 : Int) * (318090856702878672583041 : Int) = (202766960951392303489 : Int) * 563995440321 * 563995440321 := rfl
  have hBridge36 : (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) = N3.frac (202766960951392303489) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G036082F03LogY ^ 2) = (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogY) := pow_two q11EdgeS003G036082F03LogY
  have hBridge38 : (q11EdgeS003G036082F03LogY ^ 2) = N3.frac (202766960951392303489) (318090856702878672583041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 318090856702878672583041 - (202766960951392303489 : Int) * 1) * (318090856702878672583041 : Int) = (317888089741927280279552 : Int) * 1 * 318090856702878672583041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2)) = N3.frac (317888089741927280279552) (318090856702878672583041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (584228457839666276648675869306275182469937747253807453816253341653839289023029553889950782572523717715551114963356526658892425709073172781064484513959361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (318090856702878672583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (583856041511434243904664843908485412913983507541036207044122104411561684904826899187553860896786398109799459702856473444883185839179324992828851032686592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (317888089741927280279552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913 : Int) * 318090856702878672583041 * (583856041511434243904664843908485412913983507541036207044122104411561684904826899187553860896786398109799459702856473444883185839179324992828851032686592 : Int) = (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913 : Int) * 584228457839666276648675869306275182469937747253807453816253341653839289023029553889950782572523717715551114963356526658892425709073172781064484513959361 * (317888089741927280279552 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))) = N3.frac (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913) (583856041511434243904664843908485412913983507541036207044122104411561684904826899187553860896786398109799459702856473444883185839179324992828851032686592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (583856041511434243904664843908485412913983507541036207044122104411561684904826899187553860896786398109799459702856473444883185839179324992828851032686592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913 : Int) * (291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 : Int) = (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913 : Int) * 1 * 583856041511434243904664843908485412913983507541036207044122104411561684904826899187553860896786398109799459702856473444883185839179324992828851032686592 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2)))) = N3.frac (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913) (291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G036082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G036082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G036082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G036082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1156470133509 : Int) * 274877906944 - (289117533377 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G036082F03LogUp - q11EdgeS003G036082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156470133508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289117533377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1156470133508 : Int) = (1 : Int) * 1099511627776 * (289117533377 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G036082F03LogUp - q11EdgeS003G036082F03LogDown) / q11EdgeS003G036082F03LogDown) = N3.frac (1) (1156470133508) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11904640946981115959896139846385607767340968044333911214501642370980601606025560432450304196377259894788470334477807247062530840584 : Int) * 291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 - (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913 : Int) * 235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195) * (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) = (5676515354549032727734596088902498969787968015417987808023181168229906421119616557673429117132877821727908510670462076185841905532391832326180665932026047 : Int) * 235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 * 291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) = N3.frac (5676515354549032727734596088902498969787968015417987808023181168229906421119616557673429117132877821727908510670462076185841905532391832326180665932026047) (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G036082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5676515354549032727734596088902498969787968015417987808023181168229906421119616557673429117132877821727908510670462076185841905532391832326180665932026047 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960) * (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 : Int) = (7537813244678397743695268353111182672745743015060951539753044243696035444913800194962556265482143029385956550797198234711253335549813218682825913084933647861463961087107 : Int) * 112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) + ((q11EdgeS003G036082F03LogK : Rat) * L2.lo)) = N3.frac (7537813244678397743695268353111182672745743015060951539753044243696035444913800194962556265482143029385956550797198234711253335549813218682825913084933647861463961087107) (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11904640946981115959896139846385607767340968044333911214501642370980601606025560432450304196377259894788470334477807247062530840584 : Int) * 291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 + (989650271987294069951853588512970590130217635268240964418715829835972127237395016085023167711108973829404151363175261402486658878913 : Int) * 235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195) * (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) = (5676515354549032728496626798332715403650895278572975162423448747386451963722027746647127655105671984113376349808015986034483102082036783606095393268789057 : Int) * 235706194764317006567364316700044301583501427716664007604418949386689223022020565487163948289830193141615028331919909802631732425195 * 291928020755717121952332421954242706456991753770518103522061052205780842452413449593776930448393199054899729851428236722441592919589662496414425516343296 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) = N3.frac (5676515354549032728496626798332715403650895278572975162423448747386451963722027746647127655105671984113376349808015986034483102082036783606095393268789057) (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156470133508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5676515354549032728496626798332715403650895278572975162423448747386451963722027746647127655105671984113376349808015986034483102082036783606095393268789057 : Int) * 1156470133508 + (1 : Int) * 112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960) * (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) = (5676515354646218366702452203547126311920726662609995928363837214607054334221084655824269602299924348820101707465929590192023208849419801733906781245370177 : Int) * 112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 * 1156470133508 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) + ((q11EdgeS003G036082F03LogUp - q11EdgeS003G036082F03LogDown) / q11EdgeS003G036082F03LogDown)) = N3.frac (5676515354646218366702452203547126311920726662609995928363837214607054334221084655824269602299924348820101707465929590192023208849419801733906781245370177) (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G036082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5676515354646218366702452203547126311920726662609995928363837214607054334221084655824269602299924348820101707465929590192023208849419801733906781245370177 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960) * (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 : Int) = (7537813244680251412662130412792109621329174231481200054505820679021379440244256654458996554157221276791203548399825501064609950297452442260295284531229466768354787677053 : Int) * 112392287990951091951647982452383441985941825201649469855993505099225624344179178093604118222631381636136395992799871138140013274042020061119553823792168960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) + ((q11EdgeS003G036082F03LogUp - q11EdgeS003G036082F03LogDown) / q11EdgeS003G036082F03LogDown)) + ((q11EdgeS003G036082F03LogK : Rat) * L2.hi)) = N3.frac (7537813244680251412662130412792109621329174231481200054505820679021379440244256654458996554157221276791203548399825501064609950297452442260295284531229466768354787677053) (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3866149156159 : Int) * 2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 ≤ (7537813244678397743695268353111182672745743015060951539753044243696035444913800194962556265482143029385956550797198234711253335549813218682825913084933647861463961087107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133537886733813176443862180447454811564548943401828616274039856442166008723280560361394252056674417773476274904551076466893466090915101224015694379021197245740096684032 rfl
  have hInt114 : (7537813244678397743695268353111182672745743015060951539753044243696035444913800194962556265482143029385956550797198234711253335549813218682825913084933647861463961087107 : Int) * 1099511627776 < ((3866149156159 : Int)+1) * 2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010174881648280099611435336420820677974441558033441118222906575656711408730088162432263398368881414824950467511828301625681860333531387368505092360178802754259903315967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) + ((q11EdgeS003G036082F03LogK : Rat) * L2.lo))) = N3.frac (3866149156159) 1099511627776 := root129_rdn_cert (3866149156159 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3866149156161 : Int)-1) * 2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 < (7537813244680251412662130412792109621329174231481200054505820679021379440244256654458996554157221276791203548399825501064609950297452442260295284531229466768354787677053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27955701464079343020613081092293431584742584238127501760857877280813401294786916290358770343493242576524774868418780968048308514615250331786119578270924279409832624127 rfl
  have hInt118 : (7537813244680251412662130412792109621329174231481200054505820679021379440244256654458996554157221276791203548399825501064609950297452442260295284531229466768354787677053 : Int) * 1099511627776 ≤ (3866149156161 : Int) * 2143712768382093276055297516868275489538990501435269734496946432098877417453368722793657650425555832598426742416379378092575326424446488592520786739200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2115757066918013933034684435775982057954247917197142232736088554818064016158581806503298880082062590021901967547960597124527017909831238260734667160929075720590167375872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) + ((q11EdgeS003G036082F03LogUp - q11EdgeS003G036082F03LogDown) / q11EdgeS003G036082F03LogDown)) + ((q11EdgeS003G036082F03LogK : Rat) * L2.hi))) = N3.frac (3866149156161) 1099511627776 := root129_rup_cert (3866149156161 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G036082F03LogPositive.lo = N3.frac (3866149156159) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G036082F03LogPositive.hi = N3.frac (3866149156161) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3866149156159 : Int) * 1099511627776 = (3866149156159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) + ((q11EdgeS003G036082F03LogK : Rat) * L2.lo))) = q11EdgeS003G036082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3866149156161 : Int) * 1099511627776 = (3866149156161 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082F03LogY * q11EdgeS003G036082F03LogP6) / ((1 : Rat) - (q11EdgeS003G036082F03LogY ^ 2))))) + ((q11EdgeS003G036082F03LogUp - q11EdgeS003G036082F03LogDown) / q11EdgeS003G036082F03LogDown)) + ((q11EdgeS003G036082F03LogK : Rat) * L2.hi))) = q11EdgeS003G036082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G036082F03LogValue : QI := ⟨((3866149156159 : Rat) / 1099511627776), ((3866149156161 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082F03LogValue_exact : logI q11EdgeS003G036082F03LogArgument = q11EdgeS003G036082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082F03LogArgument q11EdgeS003G036082F03LogK q11EdgeS003G036082F03LogPositive q11EdgeS003G036082F03LogValue q11EdgeS003G036082F03LogK_exact q11EdgeS003G036082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F03LogArgument = N3.frac (227300825913975197535064166223082046260201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (227300825913975197535064166223082046260201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227300825913975197535064166223082046260200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F03LogPositive.lo = N3.frac (3866149156159) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082F03LogPositive.hi = N3.frac (3866149156161) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082F03LogValue.lo = N3.frac (3866149156159) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082F03LogValue.hi = N3.frac (3866149156161) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3866149156159 : Int) * 1099511627776 = (3866149156159 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082F03LogPositive.lo = q11EdgeS003G036082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3866149156161 : Int) * 1099511627776 = (3866149156161 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082F03LogPositive.hi = q11EdgeS003G036082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082F03AtanMagnitude : Rat := ((475015920945762031149 : Rat) / 40751696431250000000)
def q11EdgeS003G036082F03AtanReduced : Rat := ((40751696431250000000 : Rat) / 475015920945762031149)
def q11EdgeS003G036082F03AtanRatio : Rat := ((40751696431250000000 : Rat) / 475015920945762031149)
def q11EdgeS003G036082F03AtanDown : Rat := ((11790911131 : Rat) / 137438953472)
def q11EdgeS003G036082F03AtanUp : Rat := ((94327289049 : Rat) / 1099511627776)
def q11EdgeS003G036082F03AtanIndex : Nat := 0
theorem q11EdgeS003G036082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082F03AtanArgument = q11EdgeS003G036082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082F03AtanArgument = N3.frac (475015920945762031149) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (475015920945762031149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475015920945762031149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082F03AtanMagnitude = N3.frac (475015920945762031149) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (475015920945762031149 : Int) * 40751696431250000000 = (475015920945762031149 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082F03AtanArgument = q11EdgeS003G036082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082F03AtanMagnitude = q11EdgeS003G036082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G036082F03AtanMagnitude = N3.frac (475015920945762031149) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (475015920945762031149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434264224514512031148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (475015920945762031149 : Int) = (40751696431250000000 : Int) * 1 * (475015920945762031149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082F03AtanMagnitude) = N3.frac (40751696431250000000) (475015920945762031149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082F03AtanReduced = N3.frac (40751696431250000000) (475015920945762031149) := rfl
  have hInt14 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 475015920945762031149 = (40751696431250000000 : Int) * 475015920945762031149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082F03AtanMagnitude) = q11EdgeS003G036082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082F03AtanIndex_exact : atIdx q11EdgeS003G036082F03AtanReduced = q11EdgeS003G036082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G036082F03AtanReduced = N3.frac (40751696431250000000) (475015920945762031149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (475015920945762031149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475015920945762031148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (40751696431250000000 : Int) * 8 < (1 : Int) * 475015920945762031149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149002349495762031148 rfl
  have hBridge13 : q11EdgeS003G036082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G036082F03AtanIndex]
theorem q11EdgeS003G036082F03AtanRatio_exact : (q11EdgeS003G036082F03AtanReduced - (q11EdgeS003G036082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082F03AtanReduced * ((q11EdgeS003G036082F03AtanIndex : Rat) / 4)) = q11EdgeS003G036082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G036082F03AtanReduced = N3.frac (40751696431250000000) (475015920945762031149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G036082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G036082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G036082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 1 - (0 : Int) * 475015920945762031149) * (475015920945762031149 : Int) = (40751696431250000000 : Int) * 475015920945762031149 * 1 := rfl
  have hBridge16 : (q11EdgeS003G036082F03AtanReduced - ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (40751696431250000000) (475015920945762031149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 475015920945762031149 * 1 := rfl
  have hBridge22 : (q11EdgeS003G036082F03AtanReduced * ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082F03AtanReduced * ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (40751696431250000000 : Int) * 1 * (475015920945762031149 : Int) = (40751696431250000000 : Int) * 475015920945762031149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F03AtanReduced - ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F03AtanReduced * ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (40751696431250000000) (475015920945762031149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082F03AtanRatio = N3.frac (40751696431250000000) (475015920945762031149) := rfl
  have hInt35 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (475015920945762031149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (40751696431250000000 : Int) * 475015920945762031149 = (40751696431250000000 : Int) * 475015920945762031149 := rfl
  have hBridge38 : ((q11EdgeS003G036082F03AtanReduced - ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082F03AtanReduced * ((q11EdgeS003G036082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082F03AtanDown_exact : rdn q11EdgeS003G036082F03AtanRatio = q11EdgeS003G036082F03AtanDown := by
  have hBridge1 : q11EdgeS003G036082F03AtanRatio = N3.frac (40751696431250000000) (475015920945762031149) := rfl
  have hInt2 : 0 < (475015920945762031149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94327289048 : Int) * 475015920945762031149 ≤ (40751696431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304284931584697443848 rfl
  have hInt4 : (40751696431250000000 : Int) * 1099511627776 < ((94327289048 : Int)+1) * 475015920945762031149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170730989361064587300 rfl
  have hBridge5 : (rdn q11EdgeS003G036082F03AtanRatio) = N3.frac (94327289048) 1099511627776 := root129_rdn_cert (94327289048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94327289048 : Int) * 137438953472 = (11790911131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082F03AtanRatio) = q11EdgeS003G036082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082F03AtanUp_exact : rup q11EdgeS003G036082F03AtanRatio = q11EdgeS003G036082F03AtanUp := by
  have hBridge1 : q11EdgeS003G036082F03AtanRatio = N3.frac (40751696431250000000) (475015920945762031149) := rfl
  have hInt2 : 0 < (475015920945762031149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94327289049 : Int)-1) * 475015920945762031149 < (40751696431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304284931584697443847 rfl
  have hInt4 : (40751696431250000000 : Int) * 1099511627776 ≤ (94327289049 : Int) * 475015920945762031149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170730989361064587301 rfl
  have hBridge5 : (rup q11EdgeS003G036082F03AtanRatio) = N3.frac (94327289049) 1099511627776 := root129_rup_cert (94327289049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082F03AtanUp = N3.frac (94327289049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94327289049 : Int) * 1099511627776 = (94327289049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082F03AtanRatio) = q11EdgeS003G036082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082F03AtanH0 : Rat := ((8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G036082F03AtanH1 : Rat := ((146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G036082F03AtanH2 : Rat := ((4646395512977784539924970264958153983142546459934206961163524990712877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G036082F03AtanH3 : Rat := ((35123386898217054867778193871097946942223536719 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G036082F03AtanH4 : Rat := ((206532894978572132110175 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G036082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082F03AtanP1 : Rat := ((139025585299139699161 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G036082F03AtanP2 : Rat := ((19328113367768368434648627984133584103921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G036082F03AtanP3 : Rat := ((2687102273682123584306492062414141312109444048868619700510281 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G036082F03AtanP4 : Rat := ((373575966357306301114616415028049564558483710415289341091487294163348376527574241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G036082F03AtanP5 : Rat := ((51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G036082F03AtanP6 : Rat := ((7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G036082F03AtanH6_exact : hsum (-q11EdgeS003G036082F03AtanDown ^ 2) 6 0 = q11EdgeS003G036082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge8 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (-139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082F03AtanH5_exact : hsum (-q11EdgeS003G036082F03AtanDown ^ 2) 5 1 = q11EdgeS003G036082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge8 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (-139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-139025585299139699161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH6)) = q11EdgeS003G036082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F03AtanDown ^ 2) 5 0 q11EdgeS003G036082F03AtanH6 q11EdgeS003G036082F03AtanH5 q11EdgeS003G036082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_659d6913c8dfa13e : q11EdgeS003G036082F03AtanH4 = N3.frac (206532894978572132110175) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanH4_exact : hsum (-q11EdgeS003G036082F03AtanDown ^ 2) 4 2 = q11EdgeS003G036082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge8 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (-139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F03AtanH4 = N3.frac (206532894978572132110175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_659d6913c8dfa13e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-139025585299139699161 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-139025585299139699161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH5) = N3.frac (-139025585299139699161) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-139025585299139699161 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206532894978572132110175 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH5)) = N3.frac (206532894978572132110175) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206532894978572132110175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206532894978572132110175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH5)) = q11EdgeS003G036082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F03AtanDown ^ 2) 4 1 q11EdgeS003G036082F03AtanH5 q11EdgeS003G036082F03AtanH4 q11EdgeS003G036082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1344fc955db86191 : q11EdgeS003G036082F03AtanH3 = N3.frac (35123386898217054867778193871097946942223536719) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanH3_exact : hsum (-q11EdgeS003G036082F03AtanDown ^ 2) 3 3 = q11EdgeS003G036082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge8 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (-139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F03AtanH3 = N3.frac (35123386898217054867778193871097946942223536719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1344fc955db86191
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F03AtanH4 = N3.frac (206532894978572132110175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_659d6913c8dfa13e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-139025585299139699161 : Int) * (206532894978572132110175 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-28713356607921741202054838968151097607063175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH4) = N3.frac (-28713356607921741202054838968151097607063175) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-28713356607921741202054838968151097607063175 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35123386898217054867778193871097946942223536719 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH4)) = N3.frac (35123386898217054867778193871097946942223536719) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35123386898217054867778193871097946942223536719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35123386898217054867778193871097946942223536719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH4)) = q11EdgeS003G036082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F03AtanDown ^ 2) 3 2 q11EdgeS003G036082F03AtanH4 q11EdgeS003G036082F03AtanH3 q11EdgeS003G036082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ace9ab56e03fb90e : q11EdgeS003G036082F03AtanH2 = N3.frac (4646395512977784539924970264958153983142546459934206961163524990712877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanH2_exact : hsum (-q11EdgeS003G036082F03AtanDown ^ 2) 2 4 = q11EdgeS003G036082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge8 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (-139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F03AtanH2 = N3.frac (4646395512977784539924970264958153983142546459934206961163524990712877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ace9ab56e03fb90e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F03AtanH3 = N3.frac (35123386898217054867778193871097946942223536719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1344fc955db86191
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-139025585299139699161 : Int) * (35123386898217054867778193871097946942223536719 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4883049421212760900218019773599406213017762254189444237535096992759 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH3) = N3.frac (-4883049421212760900218019773599406213017762254189444237535096992759) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4883049421212760900218019773599406213017762254189444237535096992759 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4646395512977784539924970264958153983142546459934206961163524990712877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH3)) = N3.frac (4646395512977784539924970264958153983142546459934206961163524990712877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4646395512977784539924970264958153983142546459934206961163524990712877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4646395512977784539924970264958153983142546459934206961163524990712877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH3)) = q11EdgeS003G036082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F03AtanDown ^ 2) 2 3 q11EdgeS003G036082F03AtanH3 q11EdgeS003G036082F03AtanH2 q11EdgeS003G036082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f57138606e24766 : q11EdgeS003G036082F03AtanH1 = N3.frac (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanH1_exact : hsum (-q11EdgeS003G036082F03AtanDown ^ 2) 1 5 = q11EdgeS003G036082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge8 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (-139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F03AtanH1 = N3.frac (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7f57138606e24766
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F03AtanH2 = N3.frac (4646395512977784539924970264958153983142546459934206961163524990712877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ace9ab56e03fb90e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-139025585299139699161 : Int) * (4646395512977784539924970264958153983142546459934206961163524990712877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-645967855723032943602219585742844756597925302753207397691015552711546168206200344708796197 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH2) = N3.frac (-645967855723032943602219585742844756597925302753207397691015552711546168206200344708796197) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-645967855723032943602219585742844756597925302753207397691015552711546168206200344708796197 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH2)) = N3.frac (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH2)) = q11EdgeS003G036082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F03AtanDown ^ 2) 1 4 q11EdgeS003G036082F03AtanH2 q11EdgeS003G036082F03AtanH1 q11EdgeS003G036082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c935a854054b8c81 : q11EdgeS003G036082F03AtanH0 = N3.frac (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanH0_exact : hsum (-q11EdgeS003G036082F03AtanDown ^ 2) 0 6 = q11EdgeS003G036082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge8 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (-139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082F03AtanH0 = N3.frac (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c935a854054b8c81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082F03AtanH1 = N3.frac (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7f57138606e24766
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-139025585299139699161 : Int) * (146402566685922681408901203546309141244304949365006565695105373135057853908459668132905201883 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-20353702522806731802466265720594856608750866347591056082194358179568306318283999651589916599506337211212590720163 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH1) = N3.frac (-20353702522806731802466265720594856608750866347591056082194358179568306318283999651589916599506337211212590720163) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-20353702522806731802466265720594856608750866347591056082194358179568306318283999651589916599506337211212590720163 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH1)) = N3.frac (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082F03AtanDown ^ 2)) * q11EdgeS003G036082F03AtanH1)) = q11EdgeS003G036082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082F03AtanDown ^ 2) 0 5 q11EdgeS003G036082F03AtanH1 q11EdgeS003G036082F03AtanH0 q11EdgeS003G036082F03AtanH1_exact hBridge33
theorem q11EdgeS003G036082F03AtanP0_exact : (q11EdgeS003G036082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b1e0708bc45d423 : q11EdgeS003G036082F03AtanP1 = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanP1_exact : (q11EdgeS003G036082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G036082F03AtanP1 = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5b1e0708bc45d423
  have hBridge2 : q11EdgeS003G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge10 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (139025585299139699161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03AtanP0 * (q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139025585299139699161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (139025585299139699161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F03AtanP0 * (q11EdgeS003G036082F03AtanDown ^ 2)) = q11EdgeS003G036082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03AtanDown ^ 2) 0 q11EdgeS003G036082F03AtanP0 q11EdgeS003G036082F03AtanP1 q11EdgeS003G036082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_26a6673429f5593c : q11EdgeS003G036082F03AtanP2 = N3.frac (19328113367768368434648627984133584103921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanP2_exact : (q11EdgeS003G036082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G036082F03AtanP2 = N3.frac (19328113367768368434648627984133584103921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_26a6673429f5593c
  have hBridge2 : q11EdgeS003G036082F03AtanP1 = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5b1e0708bc45d423
  have hBridge3 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge10 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139025585299139699161 : Int) * (139025585299139699161 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (19328113367768368434648627984133584103921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03AtanP1 * (q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (19328113367768368434648627984133584103921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19328113367768368434648627984133584103921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (19328113367768368434648627984133584103921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F03AtanP1 * (q11EdgeS003G036082F03AtanDown ^ 2)) = q11EdgeS003G036082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03AtanDown ^ 2) 1 q11EdgeS003G036082F03AtanP1 q11EdgeS003G036082F03AtanP2 q11EdgeS003G036082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f94fcc9fec78a9b5 : q11EdgeS003G036082F03AtanP3 = N3.frac (2687102273682123584306492062414141312109444048868619700510281) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanP3_exact : (q11EdgeS003G036082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G036082F03AtanP3 = N3.frac (2687102273682123584306492062414141312109444048868619700510281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f94fcc9fec78a9b5
  have hBridge2 : q11EdgeS003G036082F03AtanP2 = N3.frac (19328113367768368434648627984133584103921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_26a6673429f5593c
  have hBridge3 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge10 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19328113367768368434648627984133584103921 : Int) * (139025585299139699161 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2687102273682123584306492062414141312109444048868619700510281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03AtanP2 * (q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (2687102273682123584306492062414141312109444048868619700510281) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2687102273682123584306492062414141312109444048868619700510281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2687102273682123584306492062414141312109444048868619700510281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F03AtanP2 * (q11EdgeS003G036082F03AtanDown ^ 2)) = q11EdgeS003G036082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03AtanDown ^ 2) 2 q11EdgeS003G036082F03AtanP2 q11EdgeS003G036082F03AtanP3 q11EdgeS003G036082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f13981b342181f5b : q11EdgeS003G036082F03AtanP4 = N3.frac (373575966357306301114616415028049564558483710415289341091487294163348376527574241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanP4_exact : (q11EdgeS003G036082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G036082F03AtanP4 = N3.frac (373575966357306301114616415028049564558483710415289341091487294163348376527574241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f13981b342181f5b
  have hBridge2 : q11EdgeS003G036082F03AtanP3 = N3.frac (2687102273682123584306492062414141312109444048868619700510281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f94fcc9fec78a9b5
  have hBridge3 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge10 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2687102273682123584306492062414141312109444048868619700510281 : Int) * (139025585299139699161 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (373575966357306301114616415028049564558483710415289341091487294163348376527574241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03AtanP3 * (q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (373575966357306301114616415028049564558483710415289341091487294163348376527574241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (373575966357306301114616415028049564558483710415289341091487294163348376527574241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (373575966357306301114616415028049564558483710415289341091487294163348376527574241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F03AtanP3 * (q11EdgeS003G036082F03AtanDown ^ 2)) = q11EdgeS003G036082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03AtanDown ^ 2) 3 q11EdgeS003G036082F03AtanP3 q11EdgeS003G036082F03AtanP4 q11EdgeS003G036082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12097cb5ccc32ab2 : q11EdgeS003G036082F03AtanP5 = N3.frac (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanP5_exact : (q11EdgeS003G036082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G036082F03AtanP5 = N3.frac (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_12097cb5ccc32ab2
  have hBridge2 : q11EdgeS003G036082F03AtanP4 = N3.frac (373575966357306301114616415028049564558483710415289341091487294163348376527574241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f13981b342181f5b
  have hBridge3 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge10 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (373575966357306301114616415028049564558483710415289341091487294163348376527574241 : Int) * (139025585299139699161 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03AtanP4 * (q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F03AtanP4 * (q11EdgeS003G036082F03AtanDown ^ 2)) = q11EdgeS003G036082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03AtanDown ^ 2) 4 q11EdgeS003G036082F03AtanP4 q11EdgeS003G036082F03AtanP5 q11EdgeS003G036082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4493ff84c5b3a45a : q11EdgeS003G036082F03AtanP6 = N3.frac (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanP6_exact : (q11EdgeS003G036082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G036082F03AtanP6 = N3.frac (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4493ff84c5b3a45a
  have hBridge2 : q11EdgeS003G036082F03AtanP5 = N3.frac (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_12097cb5ccc32ab2
  have hBridge3 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11790911131 : Int) * (11790911131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139025585299139699161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082F03AtanDown ^ 2) = (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanDown) := pow_two q11EdgeS003G036082F03AtanDown
  have hBridge10 : (q11EdgeS003G036082F03AtanDown ^ 2) = N3.frac (139025585299139699161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51936617376516229726550163099633415493141530672078058513457255460004018159624222032852297273832911801 : Int) * (139025585299139699161 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082F03AtanP5 * (q11EdgeS003G036082F03AtanDown ^ 2)) = N3.frac (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082F03AtanP5 * (q11EdgeS003G036082F03AtanDown ^ 2)) = q11EdgeS003G036082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082F03AtanDown ^ 2) 5 q11EdgeS003G036082F03AtanP5 q11EdgeS003G036082F03AtanP6 q11EdgeS003G036082F03AtanP5_exact hBridge19
def q11EdgeS003G036082F03AtanSeries : QI := ⟨((24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Rat) / (45045 * 2 ^ 481)), ((24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G036082F03AtanShifted : QI := ⟨((24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Rat) / (45045 * 2 ^ 481)), ((24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G036082F03AtanPositive : QI := ⟨((7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889 : Rat) / (859165191650390625 * 2 ^ 481)), ((7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G036082F03AtanValue : QI := ⟨((1633011935361 : Rat) / 1099511627776), ((1633011935363 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_01f2a88a6b6a8659 : q11EdgeS003G036082F03AtanSeries.lo = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae56889ec63bb7bd : q11EdgeS003G036082F03AtanSeries.hi = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanSeries_exact : atser q11EdgeS003G036082F03AtanRatio = q11EdgeS003G036082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082F03AtanRatio q11EdgeS003G036082F03AtanDown q11EdgeS003G036082F03AtanUp q11EdgeS003G036082F03AtanH0 q11EdgeS003G036082F03AtanP6 q11EdgeS003G036082F03AtanSeries
    q11EdgeS003G036082F03AtanDown_exact q11EdgeS003G036082F03AtanUp_exact q11EdgeS003G036082F03AtanH0_exact q11EdgeS003G036082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F03AtanDown = N3.frac (11790911131) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G036082F03AtanUp = N3.frac (94327289049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082F03AtanH0 = N3.frac (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c935a854054b8c81
  have hBridge7 : q11EdgeS003G036082F03AtanP6 = N3.frac (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4493ff84c5b3a45a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11790911131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11790911131 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11790911131 : Int) * (8312651147971997374065873208583459210444550926386953176366587175372154468232365095108568321509394584138577813723997 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (98013730948742951914176075142321393946915126976232287820396598862577385186932379494371491875559107323190673190347920789110607 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanH0) = N3.frac (98013730948742951914176075142321393946915126976232287820396598862577385186932379494371491875559107323190673190347920789110607) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11790911131 : Int) * (7220518629227638197179056483406129958481887969482369194538109879246060995330707508408350502804629820629546258531786698961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (85136493476953021151959309890271054521096660721264655244130904178903446477749778186997296036868556470395450407201847506097001034891 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanP6) = N3.frac (85136493476953021151959309890271054521096660721264655244130904178903446477749778186997296036868556470395450407201847506097001034891) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85136493476953021151959309890271054521096660721264655244130904178903446477749778186997296036868556470395450407201847506097001034891 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (85136493476953021151959309890271054521096660721264655244130904178903446477749778186997296036868556470395450407201847506097001034891 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanP6) / (13 : Rat)) = N3.frac (85136493476953021151959309890271054521096660721264655244130904178903446477749778186997296036868556470395450407201847506097001034891) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((98013730948742951914176075142321393946915126976232287820396598862577385186932379494371491875559107323190673190347920789110607 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (85136493476953021151959309890271054521096660721264655244130904178903446477749778186997296036868556470395450407201847506097001034891 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanH0) - ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanP6) / (13 : Rat))) = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((98013730948742951914176075142321393946915126976232287820396598862577385186932379494371491875559107323190673190347920789110607 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (85136493476953021151959309890271054521096660721264655244130904178903446477749778186997296036868556470395450407201847506097001034891 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (24068551410454336301713739501414542188406674698762086202608187488867225317194084548595484660982543557169547562575019206190840065230525962371940117859 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanH0) + ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanP6) / (13 : Rat))) = N3.frac (24068551410454336301713739501414542188406674698762086202608187488867225317194084548595484660982543557169547562575019206190840065230525962371940117859) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94327289049 : Int) * 137438953472 - (11790911131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G036082F03AtanUp - q11EdgeS003G036082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((24068551410454336301713739501414542188406674698762086202608187488867225317194084548595484660982543557169547562575019206190840065230525962371940117859 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanH0) + ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F03AtanUp - q11EdgeS003G036082F03AtanDown)) = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082F03AtanSeries.lo = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01f2a88a6b6a8659
  have hBridge52 : q11EdgeS003G036082F03AtanSeries.hi = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae56889ec63bb7bd
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanH0) - ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanP6) / (13 : Rat))) = q11EdgeS003G036082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanH0) + ((q11EdgeS003G036082F03AtanDown * q11EdgeS003G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G036082F03AtanUp - q11EdgeS003G036082F03AtanDown)) = q11EdgeS003G036082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_87b44ab1b4af9850 : q11EdgeS003G036082F03AtanShifted.lo = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e66d459df9c3ec0f : q11EdgeS003G036082F03AtanShifted.hi = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanShifted_exact : atanS q11EdgeS003G036082F03AtanReduced = q11EdgeS003G036082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082F03AtanReduced q11EdgeS003G036082F03AtanRatio q11EdgeS003G036082F03AtanIndex q11EdgeS003G036082F03AtanSeries q11EdgeS003G036082F03AtanShifted
    q11EdgeS003G036082F03AtanIndex_exact q11EdgeS003G036082F03AtanRatio_exact q11EdgeS003G036082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F03AtanSeries.lo = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01f2a88a6b6a8659
  have hBridge5 : q11EdgeS003G036082F03AtanSeries.hi = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae56889ec63bb7bd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G036082F03AtanSeries.lo) = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G036082F03AtanSeries.hi) = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G036082F03AtanShifted.lo = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87b44ab1b4af9850
  have hBridge17 : q11EdgeS003G036082F03AtanShifted.hi = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e66d459df9c3ec0f
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G036082F03AtanSeries.lo) = q11EdgeS003G036082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G036082F03AtanSeries.hi) = q11EdgeS003G036082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G036082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0eb262ddad85acbe : q11EdgeS003G036082F03AtanPositive.lo = N3.frac (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3515853e408d21c : q11EdgeS003G036082F03AtanPositive.hi = N3.frac (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082F03AtanPositive_exact : atanP q11EdgeS003G036082F03AtanMagnitude = q11EdgeS003G036082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082F03AtanMagnitude q11EdgeS003G036082F03AtanReduced q11EdgeS003G036082F03AtanShifted q11EdgeS003G036082F03AtanPositive
    q11EdgeS003G036082F03AtanReduced_exact q11EdgeS003G036082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F03AtanMagnitude = N3.frac (475015920945762031149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (475015920945762031149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434264224514512031148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082F03AtanShifted.lo = N3.frac (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87b44ab1b4af9850
  have hBridge24 : q11EdgeS003G036082F03AtanShifted.hi = N3.frac (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e66d459df9c3ec0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (24068551410710121069962923973170747586268511919464896945515689379690504426741677491822578484859326962477371623595992235767045221363463979015385017699 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F03AtanShifted.hi) = N3.frac (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (24068551410453746305813944216977959110389135120354255002749389124806383490028124747711393855019707665908012063478679365719518156427308710154768323229 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F03AtanShifted.lo) = N3.frac (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082F03AtanPositive.lo = N3.frac (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0eb262ddad85acbe
  have hBridge46 : q11EdgeS003G036082F03AtanPositive.hi = N3.frac (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e3515853e408d21c
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082F03AtanShifted.hi) = q11EdgeS003G036082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082F03AtanShifted.lo) = q11EdgeS003G036082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082F03AtanValue_exact : atanI q11EdgeS003G036082F03AtanArgument = q11EdgeS003G036082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082F03AtanArgument q11EdgeS003G036082F03AtanMagnitude q11EdgeS003G036082F03AtanPositive q11EdgeS003G036082F03AtanValue
    q11EdgeS003G036082F03AtanMagnitude_exact q11EdgeS003G036082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F03AtanArgument = N3.frac (475015920945762031149) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (475015920945762031149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475015920945762031149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082F03AtanPositive.lo = N3.frac (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0eb262ddad85acbe
  have hBridge10 : q11EdgeS003G036082F03AtanPositive.hi = N3.frac (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e3515853e408d21c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1633011935361 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1979281608762654247001201766579120627401817413828191536654341177027169609237022180317507263705048847054068419026431181122878933808031012450040377393967892858404864 rfl
  have hInt13 : (7966987217608642143903160642170705238051042490481881166091890682336343028763057224468989568716240562948348526194845739766477328869918461403031671202435104694262889 : Int) * 1099511627776 < ((1633011935361 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3384913774270482886123494858788355883311592137271342516783873134432366751508840488990933456376089605128487890191546774822153340990306573442516422606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS003G036082F03AtanPositive.lo) = N3.frac (1633011935361) 1099511627776 := root129_rdn_cert (1633011935361 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1633011935363 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1991654749065105037005034625834338225493058340610706797325537460729610827851819571192952478957546058827011862039906155332914282747531911190859483411404597911093247 rfl
  have hInt17 : (7966987217613532104488853455866281470513071323323200702400002946745361682472813312660488007162113493859461339080936263075354722708034017779371988644656467916694423 : Int) * 1099511627776 ≤ (1633011935363 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3372540633968032096119661999533138285220351210488827256112676850729925532894043098115488241123592393355544447178071800612117992050805674701697316588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS003G036082F03AtanPositive.hi) = N3.frac (1633011935363) 1099511627776 := root129_rup_cert (1633011935363 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082F03AtanValue.lo = N3.frac (1633011935361) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082F03AtanValue.hi = N3.frac (1633011935363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633011935361 : Int) * 1099511627776 = (1633011935361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082F03AtanPositive.lo) = q11EdgeS003G036082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633011935363 : Int) * 1099511627776 = (1633011935363 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082F03AtanPositive.hi) = q11EdgeS003G036082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082F03 : EV := ⟨⟨((703504669709 : Rat) / 137438953472), ((351752334855 : Rat) / 68719476736)⟩, ⟨((3866149156159 : Rat) / 2199023255552), ((3866149156161 : Rat) / 2199023255552)⟩, ⟨((1633011935361 : Rat) / 1099511627776), ((1633011935363 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082F03AtU_exact : edge q11EdgeS003G036082F03U q11EdgeS003G036082Y = q11EdgeS003G036082F03 := by
  refine q11Edge082_exact q11EdgeS003G036082F03U q11EdgeS003G036082Y q11EdgeS003G036082F03LogArgument q11EdgeS003G036082F03AtanArgument q11EdgeS003G036082F03LogValue q11EdgeS003G036082F03AtanValue q11EdgeS003G036082F03
    q11EdgeS003G036082F03LogArgument_exact q11EdgeS003G036082F03AtanArgument_exact q11EdgeS003G036082F03LogValue_exact q11EdgeS003G036082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082F03U = N3.frac (475015920945762031149) (82178501983928005000) := rfl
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
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (475015920945762031149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475015920945762031149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082F03LogValue.lo = N3.frac (3866149156159) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082F03LogValue.hi = N3.frac (3866149156161) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3866149156159 : Int) * (2199023255552 : Int) = (3866149156159 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.lo) = N3.frac (3866149156159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3866149156161 : Int) * (2199023255552 : Int) = (3866149156161 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.hi) = N3.frac (3866149156161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082F03AtanValue.lo = N3.frac (1633011935361) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082F03AtanValue.hi = N3.frac (1633011935363) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3866149156159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1667125900607 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.lo) - (1 : Rat)) = N3.frac (1667125900607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (475015920945762031149 : Int) * (1667125900607 : Int) * (180712436969083852335884533760000 : Int) = (791911345009367041379182212007443 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.lo) - (1 : Rat))) = N3.frac (791911345009367041379182212007443) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1633011935361 : Int) * (1129452731056774077099278336 : Int) = (831850083230493992255390625 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.lo) = N3.frac (831850083230493992255390625) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((791911345009367041379182212007443 : Int) * 1129452731056774077099278336 + (831850083230493992255390625 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (925007358326246080140044712007443 : Int) * 180712436969083852335884533760000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.lo)) = N3.frac (925007358326246080140044712007443) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3866149156161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1667125900609 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.hi) - (1 : Rat)) = N3.frac (1667125900609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (475015920945762031149 : Int) * (1667125900609 : Int) * (180712436969083852335884533760000 : Int) = (791911345010317073221073736069741 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.hi) - (1 : Rat))) = N3.frac (791911345010317073221073736069741) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (1633011935363 : Int) * (1129452731056774077099278336 : Int) = (831850083231512784666171875 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.hi) = N3.frac (831850083231512784666171875) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((791911345010317073221073736069741 : Int) * 1129452731056774077099278336 + (831850083231512784666171875 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (925007358327359118767661236069741 : Int) * 180712436969083852335884533760000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.hi)) = N3.frac (925007358327359118767661236069741) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5628037357672 : Int) * 180712436969083852335884533760000 ≤ (925007358326246080140044712007443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118001783265690931202706550816768 rfl
  have hInt80 : (925007358326246080140044712007443 : Int) * 1099511627776 < ((5628037357672 : Int)+1) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62710653703392921133177982943231 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.lo))) = N3.frac (5628037357672) 1099511627776 := root129_rdn_cert (5628037357672 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5628037357680 : Int)-1) * 180712436969083852335884533760000 < (925007358327359118767661236069741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76813637710313443703860825686015 rfl
  have hInt84 : (925007358327359118767661236069741 : Int) * 1099511627776 ≤ (5628037357680 : Int) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103898799258770408632023708073984 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.hi))) = N3.frac (5628037357680) 1099511627776 := root129_rup_cert (5628037357680 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082F03.g.lo = N3.frac (703504669709) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5628037357672 : Int) * 137438953472 = (703504669709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.lo))) = q11EdgeS003G036082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082F03.g.hi = N3.frac (351752334855) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5628037357680 : Int) * 68719476736 = (351752334855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082F03AtanValue.hi))) = q11EdgeS003G036082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082F03.l.lo = N3.frac (3866149156159) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3866149156159 : Int) * 2199023255552 = (3866149156159 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.lo) = q11EdgeS003G036082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082F03.l.hi = N3.frac (3866149156161) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3866149156161 : Int) * 2199023255552 = (3866149156161 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082F03LogValue.hi) = q11EdgeS003G036082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082F03.a.lo = N3.frac (1633011935361) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1633011935361 : Int) * 1099511627776 = (1633011935361 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082F03AtanValue.lo = q11EdgeS003G036082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082F03.a.hi = N3.frac (1633011935363) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1633011935363 : Int) * 1099511627776 = (1633011935363 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082F03AtanValue.hi = q11EdgeS003G036082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082F03_exact : edge (q11EdgeS003G036082X + frequencyEdge 3) q11EdgeS003G036082Y = q11EdgeS003G036082F03 := by
  rw [q11EdgeS003G036082F03U_exact]
  exact q11EdgeS003G036082F03AtU_exact

end Li2Lean.P0.Q11Data
end
