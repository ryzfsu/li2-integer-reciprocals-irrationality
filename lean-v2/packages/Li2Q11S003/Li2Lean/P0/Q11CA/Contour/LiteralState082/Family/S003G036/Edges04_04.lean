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
def q11EdgeS003G036082P04U : Rat := ((125757287514068009899 : Rat) / 82178501983928005000)
def q11EdgeS003G036082P04LogArgument : Rat := ((17475596124920719767017249327518361990201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082P04AtanArgument : Rat := ((125757287514068009899 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082P04U_exact : q11EdgeS003G036082X - pinnedEdge 4 = q11EdgeS003G036082P04U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (24 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (125757287514068009899 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 4) = N3.frac (125757287514068009899) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P04U = N3.frac (125757287514068009899) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125757287514068009899 : Int) * 82178501983928005000 = (125757287514068009899 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 4) = q11EdgeS003G036082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P04LogArgument_exact : q11EdgeS003G036082P04U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P04LogArgument := by
  have hBridge1 : q11EdgeS003G036082P04U = N3.frac (125757287514068009899) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125757287514068009899 : Int) * (125757287514068009899 : Int) * (6753306188322459053755329023280025000000 : Int) = (15814895362895965781040686827518361990201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082P04U * q11EdgeS003G036082P04U) = N3.frac (15814895362895965781040686827518361990201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04U ^ 2) = (q11EdgeS003G036082P04U * q11EdgeS003G036082P04U) := pow_two q11EdgeS003G036082P04U
  have hBridge8 : (q11EdgeS003G036082P04U ^ 2) = N3.frac (15814895362895965781040686827518361990201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((15814895362895965781040686827518361990201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (17475596124920719767017249327518361990201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P04U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (17475596124920719767017249327518361990201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P04LogArgument = N3.frac (17475596124920719767017249327518361990201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17475596124920719767017249327518361990201 : Int) * 6753306188322459053755329023280025000000 = (17475596124920719767017249327518361990201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082P04U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P04AtanArgument_exact : q11EdgeS003G036082P04U / q11EdgeS003G036082Y = q11EdgeS003G036082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P04U = N3.frac (125757287514068009899) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (125757287514068009899 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (125757287514068009899 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P04U / q11EdgeS003G036082Y) = N3.frac (125757287514068009899) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P04AtanArgument = N3.frac (125757287514068009899) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125757287514068009899 : Int) * 40751696431250000000 = (125757287514068009899 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082P04U / q11EdgeS003G036082Y) = q11EdgeS003G036082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P04LogK : Int := 1
def q11EdgeS003G036082P04LogDown : Rat := ((88913029253 : Rat) / 68719476736)
def q11EdgeS003G036082P04LogUp : Rat := ((1422608468049 : Rat) / 1099511627776)
def q11EdgeS003G036082P04LogY : Rat := ((20193552517 : Rat) / 157632505989)
theorem q11EdgeS003G036082P04LogK_exact : logRed q11EdgeS003G036082P04LogArgument = q11EdgeS003G036082P04LogK := by
  have hBridge1 : q11EdgeS003G036082P04LogArgument = N3.frac (17475596124920719767017249327518361990201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1513372146644005611913056469892348950199 : Int) * 17475596124920719767017249327518361990201 + (3916167827128310261321689586745612526667 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P04LogArgument.num = (17475596124920719767017249327518361990201 : Int) ∧ q11EdgeS003G036082P04LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (-1513372146644005611913056469892348950199) (3916167827128310261321689586745612526667) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 17475596124920719767017249327518361990201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17475596124920719767017249327518361990201 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17475596124920719767017249327518361990201 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13506612376644918107510658046560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17475596124920719767017249327518361990201 : Int) * 1 * (13506612376644918107510658046560050000000 : Int) = (17475596124920719767017249327518361990201 : Int) * 6753306188322459053755329023280025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P04LogArgument / pow2z (1 : Int)) = N3.frac (17475596124920719767017249327518361990201) (13506612376644918107510658046560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13506612376644918107510658046560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13506612376644918107510658046560049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (17475596124920719767017249327518361990201 : Int) * 3 ≤ (4 : Int) * 13506612376644918107510658046560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1599661131817513128990884203685114029397 rfl
  have hBridge42 : (q11EdgeS003G036082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13506612376644918107510658046560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13506612376644918107510658046560049999999 rfl
  have hInt45 : (2 : Int) * 13506612376644918107510658046560050000000 ≤ (17475596124920719767017249327518361990201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25413563621472323086030431889434985970603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17475596124920719767017249327518361990201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G036082P04LogDown_exact : rdn (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK) = q11EdgeS003G036082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogArgument = N3.frac (17475596124920719767017249327518361990201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13506612376644918107510658046560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17475596124920719767017249327518361990201 : Int) * 1 * (13506612376644918107510658046560050000000 : Int) = (17475596124920719767017249327518361990201 : Int) * 6753306188322459053755329023280025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK) = N3.frac (17475596124920719767017249327518361990201) (13506612376644918107510658046560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13506612376644918107510658046560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1422608468048 : Int) * 13506612376644918107510658046560050000000 ≤ (17475596124920719767017249327518361990201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10555106992522677920578555636826071422976 rfl
  have hInt18 : (17475596124920719767017249327518361990201 : Int) * 1099511627776 < ((1422608468048 : Int)+1) * 13506612376644918107510658046560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2951505384122240186932102409733978577023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK)) = N3.frac (1422608468048) 1099511627776 := root129_rdn_cert (1422608468048 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P04LogDown = N3.frac (88913029253) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1422608468048 : Int) * 68719476736 = (88913029253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK)) = q11EdgeS003G036082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P04LogUp_exact : rup (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK) = q11EdgeS003G036082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogArgument = N3.frac (17475596124920719767017249327518361990201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13506612376644918107510658046560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17475596124920719767017249327518361990201 : Int) * 1 * (13506612376644918107510658046560050000000 : Int) = (17475596124920719767017249327518361990201 : Int) * 6753306188322459053755329023280025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK) = N3.frac (17475596124920719767017249327518361990201) (13506612376644918107510658046560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13506612376644918107510658046560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1422608468049 : Int)-1) * 13506612376644918107510658046560050000000 < (17475596124920719767017249327518361990201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10555106992522677920578555636826071422975 rfl
  have hInt18 : (17475596124920719767017249327518361990201 : Int) * 1099511627776 ≤ (1422608468049 : Int) * 13506612376644918107510658046560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2951505384122240186932102409733978577024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK)) = N3.frac (1422608468049) 1099511627776 := root129_rup_cert (1422608468049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P04LogUp = N3.frac (1422608468049) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1422608468049 : Int) * 1099511627776 = (1422608468049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P04LogArgument / pow2z q11EdgeS003G036082P04LogK)) = q11EdgeS003G036082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P04LogY_exact : logCoordinate q11EdgeS003G036082P04LogDown = q11EdgeS003G036082P04LogY := by
  have hBridge1 : q11EdgeS003G036082P04LogDown = N3.frac (88913029253) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((88913029253 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (20193552517 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P04LogDown - (1 : Rat)) = N3.frac (20193552517) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((88913029253 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (157632505989 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P04LogDown + (1 : Rat)) = N3.frac (157632505989) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20193552517 : Int) * 68719476736 * (157632505989 : Int) = (20193552517 : Int) * 68719476736 * (157632505989 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P04LogDown - (1 : Rat)) / (q11EdgeS003G036082P04LogDown + (1 : Rat))) = N3.frac (20193552517) (157632505989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P04LogDown = ((q11EdgeS003G036082P04LogDown - (1 : Rat)) / (q11EdgeS003G036082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P04LogDown = N3.frac (20193552517) (157632505989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt23 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20193552517 : Int) * 157632505989 = (20193552517 : Int) * 157632505989 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P04LogDown = q11EdgeS003G036082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P04LogH0 : Rat := ((174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412 : Rat) / 173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685)
def q11EdgeS003G036082P04LogH1 : Rat := ((2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743 : Rat) / 6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485)
def q11EdgeS003G036082P04LogH2 : Rat := ((56920988854546316374415041716509585015578912979939458823888108184032 : Rat) / 281265272769121032796048386265457413513667121229401840736412980485285)
def q11EdgeS003G036082P04LogH3 : Rat := ((327595770316432549170651221075759716821688555 : Rat) / 2263885980061072190876412456818110131138259017)
def q11EdgeS003G036082P04LogH4 : Rat := ((10259188609533513439516 : Rat) / 91109358796031109849777)
def q11EdgeS003G036082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P04LogP1 : Rat := ((407779563256837035289 : Rat) / 24848006944372120868121)
def q11EdgeS003G036082P04LogP2 : Rat := ((166284172209936757090693260110043031313521 : Rat) / 617423449107565142966294306404939126674070641)
def q11EdgeS003G036082P04LogP3 : Rat := ((67807287120292688869965728972079285040580487428102325099842569 : Rat) / 15341742151042965425239002887206768009836388430694645858349798935561)
def q11EdgeS003G036082P04LogP4 : Rat := ((27650425927543903694455557304515015519422885457432020495114071877588563342597417441 : Rat) / 381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881)
def q11EdgeS003G036082P04LogP5 : Rat := ((11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449 : Rat) / 9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601)
def q11EdgeS003G036082P04LogP6 : Rat := ((4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761 : Rat) / 235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721)
theorem q11EdgeS003G036082P04LogH6_exact : hsum (q11EdgeS003G036082P04LogY ^ 2) 6 0 = q11EdgeS003G036082P04LogH6 := by
  have hBridge1 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt2 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge6 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge8 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P04LogH5_exact : hsum (q11EdgeS003G036082P04LogY ^ 2) 5 1 = q11EdgeS003G036082P04LogH5 := by
  have hBridge1 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt2 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge6 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge8 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (407779563256837035289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24848006944372120868121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH6)) = q11EdgeS003G036082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 5 0 q11EdgeS003G036082P04LogH6 q11EdgeS003G036082P04LogH5 q11EdgeS003G036082P04LogH6_exact hBridge32
theorem q11EdgeS003G036082P04LogH4_exact : hsum (q11EdgeS003G036082P04LogY ^ 2) 4 2 = q11EdgeS003G036082P04LogH4 := by
  have hBridge1 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt2 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge6 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge8 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogH4 = N3.frac (10259188609533513439516) (91109358796031109849777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273328076388093329549331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (407779563256837035289 : Int) * (1 : Int) * (273328076388093329549331 : Int) = (407779563256837035289 : Int) * 24848006944372120868121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH5) = N3.frac (407779563256837035289) (273328076388093329549331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273328076388093329549331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91109358796031109849777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273328076388093329549331 + (407779563256837035289 : Int) * 9) * (91109358796031109849777 : Int) = (10259188609533513439516 : Int) * 9 * 273328076388093329549331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH5)) = N3.frac (10259188609533513439516) (91109358796031109849777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91109358796031109849777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91109358796031109849777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10259188609533513439516 : Int) * 91109358796031109849777 = (10259188609533513439516 : Int) * 91109358796031109849777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH5)) = q11EdgeS003G036082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 4 1 q11EdgeS003G036082P04LogH5 q11EdgeS003G036082P04LogH4 q11EdgeS003G036082P04LogH5_exact hBridge32
theorem q11EdgeS003G036082P04LogH3_exact : hsum (q11EdgeS003G036082P04LogY ^ 2) 3 3 = q11EdgeS003G036082P04LogH3 := by
  have hBridge1 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt2 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge6 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge8 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogH3 = N3.frac (327595770316432549170651221075759716821688555) (2263885980061072190876412456818110131138259017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P04LogH4 = N3.frac (10259188609533513439516) (91109358796031109849777) := rfl
  have hInt19 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91109358796031109849777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2263885980061072190876412456818110131138259017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (407779563256837035289 : Int) * (10259188609533513439516 : Int) * (2263885980061072190876412456818110131138259017 : Int) = (4183487450565093331163727244601126659080124 : Int) * 24848006944372120868121 * 91109358796031109849777 := rfl
  have hBridge23 : ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH4) = N3.frac (4183487450565093331163727244601126659080124) (2263885980061072190876412456818110131138259017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2263885980061072190876412456818110131138259017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2263885980061072190876412456818110131138259017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2263885980061072190876412456818110131138259017 + (4183487450565093331163727244601126659080124 : Int) * 7) * (2263885980061072190876412456818110131138259017 : Int) = (327595770316432549170651221075759716821688555 : Int) * 7 * 2263885980061072190876412456818110131138259017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH4)) = N3.frac (327595770316432549170651221075759716821688555) (2263885980061072190876412456818110131138259017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2263885980061072190876412456818110131138259017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2263885980061072190876412456818110131138259017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327595770316432549170651221075759716821688555 : Int) * 2263885980061072190876412456818110131138259017 = (327595770316432549170651221075759716821688555 : Int) * 2263885980061072190876412456818110131138259017 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH4)) = q11EdgeS003G036082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 3 2 q11EdgeS003G036082P04LogH4 q11EdgeS003G036082P04LogH3 q11EdgeS003G036082P04LogH4_exact hBridge32
theorem q11EdgeS003G036082P04LogH2_exact : hsum (q11EdgeS003G036082P04LogY ^ 2) 2 4 = q11EdgeS003G036082P04LogH2 := by
  have hBridge1 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt2 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge6 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge8 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogH2 = N3.frac (56920988854546316374415041716509585015578912979939458823888108184032) (281265272769121032796048386265457413513667121229401840736412980485285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P04LogH3 = N3.frac (327595770316432549170651221075759716821688555) (2263885980061072190876412456818110131138259017) := rfl
  have hInt19 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2263885980061072190876412456818110131138259017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56253054553824206559209677253091482702733424245880368147282596097057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (407779563256837035289 : Int) * (327595770316432549170651221075759716821688555 : Int) * (56253054553824206559209677253091482702733424245880368147282596097057 : Int) = (133586860144421963041072892683620462569097746811818135321102417395 : Int) * 24848006944372120868121 * 2263885980061072190876412456818110131138259017 := rfl
  have hBridge23 : ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH3) = N3.frac (133586860144421963041072892683620462569097746811818135321102417395) (56253054553824206559209677253091482702733424245880368147282596097057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56253054553824206559209677253091482702733424245880368147282596097057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (281265272769121032796048386265457413513667121229401840736412980485285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56253054553824206559209677253091482702733424245880368147282596097057 + (133586860144421963041072892683620462569097746811818135321102417395 : Int) * 5) * (281265272769121032796048386265457413513667121229401840736412980485285 : Int) = (56920988854546316374415041716509585015578912979939458823888108184032 : Int) * 5 * 56253054553824206559209677253091482702733424245880368147282596097057 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH3)) = N3.frac (56920988854546316374415041716509585015578912979939458823888108184032) (281265272769121032796048386265457413513667121229401840736412980485285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281265272769121032796048386265457413513667121229401840736412980485285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281265272769121032796048386265457413513667121229401840736412980485285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56920988854546316374415041716509585015578912979939458823888108184032 : Int) * 281265272769121032796048386265457413513667121229401840736412980485285 = (56920988854546316374415041716509585015578912979939458823888108184032 : Int) * 281265272769121032796048386265457413513667121229401840736412980485285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH3)) = q11EdgeS003G036082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 2 3 q11EdgeS003G036082P04LogH3 q11EdgeS003G036082P04LogH2 q11EdgeS003G036082P04LogH3_exact hBridge32
theorem q11EdgeS003G036082P04LogH1_exact : hsum (q11EdgeS003G036082P04LogY ^ 2) 1 5 = q11EdgeS003G036082P04LogH1 := by
  have hBridge1 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt2 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge6 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge8 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogH1 = N3.frac (2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743) (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P04LogH2 = N3.frac (56920988854546316374415041716509585015578912979939458823888108184032) (281265272769121032796048386265457413513667121229401840736412980485285) := rfl
  have hInt19 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (281265272769121032796048386265457413513667121229401840736412980485285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (407779563256837035289 : Int) * (56920988854546316374415041716509585015578912979939458823888108184032 : Int) * (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) = (23211215975254185477538598038525643069039696747527727173454557651215805015865676490305248 : Int) * 24848006944372120868121 * 281265272769121032796048386265457413513667121229401840736412980485285 := rfl
  have hBridge23 : ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH2) = N3.frac (23211215975254185477538598038525643069039696747527727173454557651215805015865676490305248) (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 + (23211215975254185477538598038525643069039696747527727173454557651215805015865676490305248 : Int) * 3) * (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) = (2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743 : Int) * 3 * 6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH2)) = N3.frac (2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743) (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743 : Int) * 6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 = (2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743 : Int) * 6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH2)) = q11EdgeS003G036082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 1 4 q11EdgeS003G036082P04LogH2 q11EdgeS003G036082P04LogH1 q11EdgeS003G036082P04LogH2_exact hBridge32
theorem q11EdgeS003G036082P04LogH0_exact : hsum (q11EdgeS003G036082P04LogY ^ 2) 0 6 = q11EdgeS003G036082P04LogH0 := by
  have hBridge1 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt2 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge6 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge8 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P04LogH0 = N3.frac (174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412) (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P04LogH1 = N3.frac (2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743) (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485) := rfl
  have hInt19 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (407779563256837035289 : Int) * (2352838366301200255200137670708614201655474101109037007718411815822711655033464771845671743 : Int) * (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) = (959439401424233396956015095249290164176109712854934490284808889298402545080045376950624312884453436118801138727 : Int) * 24848006944372120868121 * 6988881450977838209167797218010265675759303213084527841634871774514487550052797286066099485 := rfl
  have hBridge23 : ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH1) = N3.frac (959439401424233396956015095249290164176109712854934490284808889298402545080045376950624312884453436118801138727) (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 + (959439401424233396956015095249290164176109712854934490284808889298402545080045376950624312884453436118801138727 : Int) * 1) * (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) = (174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412 : Int) * 1 * 173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH1)) = N3.frac (174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412) (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412 : Int) * 173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 = (174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412 : Int) * 173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P04LogY ^ 2) * q11EdgeS003G036082P04LogH1)) = q11EdgeS003G036082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 0 5 q11EdgeS003G036082P04LogH1 q11EdgeS003G036082P04LogH0 q11EdgeS003G036082P04LogH1_exact hBridge32
theorem q11EdgeS003G036082P04LogP0_exact : (q11EdgeS003G036082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P04LogP0 := by
  have hBridge1 : q11EdgeS003G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P04LogP1_exact : (q11EdgeS003G036082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P04LogP1 := by
  have hBridge1 : q11EdgeS003G036082P04LogP1 = N3.frac (407779563256837035289) (24848006944372120868121) := rfl
  have hBridge2 : q11EdgeS003G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt4 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge8 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge10 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (407779563256837035289 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 1 * 24848006944372120868121 := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogP0 * (q11EdgeS003G036082P04LogY ^ 2)) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407779563256837035289 : Int) * 24848006944372120868121 = (407779563256837035289 : Int) * 24848006944372120868121 := rfl
  have hBridge19 : (q11EdgeS003G036082P04LogP0 * (q11EdgeS003G036082P04LogY ^ 2)) = q11EdgeS003G036082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 0 q11EdgeS003G036082P04LogP0 q11EdgeS003G036082P04LogP1 q11EdgeS003G036082P04LogP0_exact hBridge19
theorem q11EdgeS003G036082P04LogP2_exact : (q11EdgeS003G036082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P04LogP2 := by
  have hBridge1 : q11EdgeS003G036082P04LogP2 = N3.frac (166284172209936757090693260110043031313521) (617423449107565142966294306404939126674070641) := rfl
  have hBridge2 : q11EdgeS003G036082P04LogP1 = N3.frac (407779563256837035289) (24848006944372120868121) := rfl
  have hBridge3 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt4 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge8 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge10 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge9.trans hBridge8
  have hInt11 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (617423449107565142966294306404939126674070641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407779563256837035289 : Int) * (407779563256837035289 : Int) * (617423449107565142966294306404939126674070641 : Int) = (166284172209936757090693260110043031313521 : Int) * 24848006944372120868121 * 24848006944372120868121 := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogP1 * (q11EdgeS003G036082P04LogY ^ 2)) = N3.frac (166284172209936757090693260110043031313521) (617423449107565142966294306404939126674070641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (617423449107565142966294306404939126674070641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (617423449107565142966294306404939126674070641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166284172209936757090693260110043031313521 : Int) * 617423449107565142966294306404939126674070641 = (166284172209936757090693260110043031313521 : Int) * 617423449107565142966294306404939126674070641 := rfl
  have hBridge19 : (q11EdgeS003G036082P04LogP1 * (q11EdgeS003G036082P04LogY ^ 2)) = q11EdgeS003G036082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 1 q11EdgeS003G036082P04LogP1 q11EdgeS003G036082P04LogP2 q11EdgeS003G036082P04LogP1_exact hBridge19
theorem q11EdgeS003G036082P04LogP3_exact : (q11EdgeS003G036082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P04LogP3 := by
  have hBridge1 : q11EdgeS003G036082P04LogP3 = N3.frac (67807287120292688869965728972079285040580487428102325099842569) (15341742151042965425239002887206768009836388430694645858349798935561) := rfl
  have hBridge2 : q11EdgeS003G036082P04LogP2 = N3.frac (166284172209936757090693260110043031313521) (617423449107565142966294306404939126674070641) := rfl
  have hBridge3 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt4 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge8 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge10 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge9.trans hBridge8
  have hInt11 : (617423449107565142966294306404939126674070641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15341742151042965425239002887206768009836388430694645858349798935561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166284172209936757090693260110043031313521 : Int) * (407779563256837035289 : Int) * (15341742151042965425239002887206768009836388430694645858349798935561 : Int) = (67807287120292688869965728972079285040580487428102325099842569 : Int) * 617423449107565142966294306404939126674070641 * 24848006944372120868121 := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogP2 * (q11EdgeS003G036082P04LogY ^ 2)) = N3.frac (67807287120292688869965728972079285040580487428102325099842569) (15341742151042965425239002887206768009836388430694645858349798935561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15341742151042965425239002887206768009836388430694645858349798935561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15341742151042965425239002887206768009836388430694645858349798935561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67807287120292688869965728972079285040580487428102325099842569 : Int) * 15341742151042965425239002887206768009836388430694645858349798935561 = (67807287120292688869965728972079285040580487428102325099842569 : Int) * 15341742151042965425239002887206768009836388430694645858349798935561 := rfl
  have hBridge19 : (q11EdgeS003G036082P04LogP2 * (q11EdgeS003G036082P04LogY ^ 2)) = q11EdgeS003G036082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 2 q11EdgeS003G036082P04LogP2 q11EdgeS003G036082P04LogP3 q11EdgeS003G036082P04LogP2_exact hBridge19
theorem q11EdgeS003G036082P04LogP4_exact : (q11EdgeS003G036082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P04LogP4 := by
  have hBridge1 : q11EdgeS003G036082P04LogP4 = N3.frac (27650425927543903694455557304515015519422885457432020495114071877588563342597417441) (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881) := rfl
  have hBridge2 : q11EdgeS003G036082P04LogP3 = N3.frac (67807287120292688869965728972079285040580487428102325099842569) (15341742151042965425239002887206768009836388430694645858349798935561) := rfl
  have hBridge3 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt4 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge8 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge10 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge9.trans hBridge8
  have hInt11 : (15341742151042965425239002887206768009836388430694645858349798935561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67807287120292688869965728972079285040580487428102325099842569 : Int) * (407779563256837035289 : Int) * (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 : Int) = (27650425927543903694455557304515015519422885457432020495114071877588563342597417441 : Int) * 15341742151042965425239002887206768009836388430694645858349798935561 * 24848006944372120868121 := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogP3 * (q11EdgeS003G036082P04LogY ^ 2)) = N3.frac (27650425927543903694455557304515015519422885457432020495114071877588563342597417441) (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27650425927543903694455557304515015519422885457432020495114071877588563342597417441 : Int) * 381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 = (27650425927543903694455557304515015519422885457432020495114071877588563342597417441 : Int) * 381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 := rfl
  have hBridge19 : (q11EdgeS003G036082P04LogP3 * (q11EdgeS003G036082P04LogY ^ 2)) = q11EdgeS003G036082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 3 q11EdgeS003G036082P04LogP3 q11EdgeS003G036082P04LogP4 q11EdgeS003G036082P04LogP3_exact hBridge19
theorem q11EdgeS003G036082P04LogP5_exact : (q11EdgeS003G036082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P04LogP5 := by
  have hBridge1 : q11EdgeS003G036082P04LogP5 = N3.frac (11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449) (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601) := rfl
  have hBridge2 : q11EdgeS003G036082P04LogP4 = N3.frac (27650425927543903694455557304515015519422885457432020495114071877588563342597417441) (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881) := rfl
  have hBridge3 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt4 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge8 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge10 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge9.trans hBridge8
  have hInt11 : (381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27650425927543903694455557304515015519422885457432020495114071877588563342597417441 : Int) * (407779563256837035289 : Int) * (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 : Int) = (11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449 : Int) * 381211715507882084136425302800559945950507447986428791361902096791699320911970761058150881 * 24848006944372120868121 := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogP4 * (q11EdgeS003G036082P04LogY ^ 2)) = N3.frac (11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449) (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449 : Int) * 9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 = (11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449 : Int) * 9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 := rfl
  have hBridge19 : (q11EdgeS003G036082P04LogP4 * (q11EdgeS003G036082P04LogY ^ 2)) = q11EdgeS003G036082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 4 q11EdgeS003G036082P04LogP4 q11EdgeS003G036082P04LogP5 q11EdgeS003G036082P04LogP4_exact hBridge19
theorem q11EdgeS003G036082P04LogP6_exact : (q11EdgeS003G036082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P04LogP6 := by
  have hBridge1 : q11EdgeS003G036082P04LogP6 = N3.frac (4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761) (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721) := rfl
  have hBridge2 : q11EdgeS003G036082P04LogP5 = N3.frac (11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449) (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601) := rfl
  have hBridge3 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hInt4 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge8 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge10 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge9.trans hBridge8
  have hInt11 : (9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11275278608599376131547646830826290400510367004023082716849332620615837984546890500465062983214381075449 : Int) * (407779563256837035289 : Int) * (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 : Int) = (4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761 : Int) * 9472351354215863347867776926892565530342288407502505095567256653396444641724671203702466607913645830400720964601 * 24848006944372120868121 := rfl
  have hBridge15 : (q11EdgeS003G036082P04LogP5 * (q11EdgeS003G036082P04LogY ^ 2)) = N3.frac (4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761) (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761 : Int) * 235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 = (4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761 : Int) * 235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 := rfl
  have hBridge19 : (q11EdgeS003G036082P04LogP5 * (q11EdgeS003G036082P04LogY ^ 2)) = q11EdgeS003G036082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04LogY ^ 2) 5 q11EdgeS003G036082P04LogP5 q11EdgeS003G036082P04LogP6 q11EdgeS003G036082P04LogP5_exact hBridge19
def q11EdgeS003G036082P04LogPositive : QI := ⟨((522693099831 : Rat) / 549755813888), ((1045386199675 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P04LogPositive_exact : logPos q11EdgeS003G036082P04LogArgument q11EdgeS003G036082P04LogK = q11EdgeS003G036082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P04LogArgument q11EdgeS003G036082P04LogK q11EdgeS003G036082P04LogDown q11EdgeS003G036082P04LogUp q11EdgeS003G036082P04LogY q11EdgeS003G036082P04LogH0 q11EdgeS003G036082P04LogP6 q11EdgeS003G036082P04LogPositive
    q11EdgeS003G036082P04LogDown_exact q11EdgeS003G036082P04LogUp_exact q11EdgeS003G036082P04LogY_exact q11EdgeS003G036082P04LogH0_exact q11EdgeS003G036082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P04LogDown = N3.frac (88913029253) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G036082P04LogUp = N3.frac (1422608468049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P04LogY = N3.frac (20193552517) (157632505989) := rfl
  have hBridge7 : q11EdgeS003G036082P04LogH0 = N3.frac (174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412) (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685) := rfl
  have hBridge8 : q11EdgeS003G036082P04LogP6 = N3.frac (4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761) (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (88913029253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88913029252 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (157632505989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157632505988 rfl
  have hInt15 : (0 : Int) * 157632505989 ≤ (20193552517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20193552517 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G036082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20193552517 : Int) * (174619214228715061441198592088279658220451397183734194575684514201566554310032350778162512124634626993465352156412 : Int) * (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 : Int) = (3526182273004831242641725476761135978457496052475762356332781768752966538130370975407790505349458589629248404590404920289004 : Int) * 157632505989 * 173659774827290828044242576993030368056275287470879260085399705312268151764952305401211887811750173557346551017685 := rfl
  have hBridge21 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0) = N3.frac (3526182273004831242641725476761135978457496052475762356332781768752966538130370975407790505349458589629248404590404920289004) (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3526182273004831242641725476761135978457496052475762356332781768752966538130370975407790505349458589629248404590404920289004 : Int) * (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 : Int) = (7052364546009662485283450953522271956914992104951524712665563537505933076260741950815581010698917179258496809180809840578008 : Int) * 1 * 27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) = N3.frac (7052364546009662485283450953522271956914992104951524712665563537505933076260741950815581010698917179258496809180809840578008) (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37101813535127036648664380497838645050082814381878694797315091599372307406102508015127119112240256708151946841091830216949362606914819620406594069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20193552517 : Int) * (4597828186613810770885274724714366903705053394494994986012291293594369241394540590637871032205800902593502855714388584519761 : Int) * (37101813535127036648664380497838645050082814381878694797315091599372307406102508015127119112240256708151946841091830216949362606914819620406594069 : Int) = (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437 : Int) * 157632505989 * 235369052229088435751851545715507511204277860082524801440528163748269771257290520388969232250351448849679600846022874407995608630384721 := rfl
  have hBridge31 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) = N3.frac (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437) (37101813535127036648664380497838645050082814381878694797315091599372307406102508015127119112240256708151946841091830216949362606914819620406594069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (157632505989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (20193552517 : Int) * (20193552517 : Int) * (24848006944372120868121 : Int) = (407779563256837035289 : Int) * 157632505989 * 157632505989 := rfl
  have hBridge36 : (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) = N3.frac (407779563256837035289) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G036082P04LogY ^ 2) = (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogY) := pow_two q11EdgeS003G036082P04LogY
  have hBridge38 : (q11EdgeS003G036082P04LogY ^ 2) = N3.frac (407779563256837035289) (24848006944372120868121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 24848006944372120868121 - (407779563256837035289 : Int) * 1) * (24848006944372120868121 : Int) = (24440227381115283832832 : Int) * 1 * 24848006944372120868121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2)) = N3.frac (24440227381115283832832) (24848006944372120868121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37101813535127036648664380497838645050082814381878694797315091599372307406102508015127119112240256708151946841091830216949362606914819620406594069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (24848006944372120868121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36492937283874322398493642698427384052115523930362400448276851924227631499069652382553983728669908760137774055549621195962954870215541501510811648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24440227381115283832832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437 : Int) * 24848006944372120868121 * (36492937283874322398493642698427384052115523930362400448276851924227631499069652382553983728669908760137774055549621195962954870215541501510811648 : Int) = (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437 : Int) * 37101813535127036648664380497838645050082814381878694797315091599372307406102508015127119112240256708151946841091830216949362606914819620406594069 * (24440227381115283832832 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))) = N3.frac (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437) (36492937283874322398493642698427384052115523930362400448276851924227631499069652382553983728669908760137774055549621195962954870215541501510811648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36492937283874322398493642698427384052115523930362400448276851924227631499069652382553983728669908760137774055549621195962954870215541501510811648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437 : Int) * (18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 : Int) = (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437 : Int) * 1 * 36492937283874322398493642698427384052115523930362400448276851924227631499069652382553983728669908760137774055549621195962954870215541501510811648 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2)))) = N3.frac (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437) (18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G036082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G036082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G036082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1422608468049 : Int) * 68719476736 - (88913029253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS003G036082P04LogUp - q11EdgeS003G036082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1422608468048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (88913029253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1422608468048 : Int) = (1 : Int) * 1099511627776 * (88913029253 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G036082P04LogUp - q11EdgeS003G036082P04LogDown) / q11EdgeS003G036082P04LogDown) = N3.frac (1) (1422608468048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7052364546009662485283450953522271956914992104951524712665563537505933076260741950815581010698917179258496809180809840578008 : Int) * 18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 - (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437 : Int) * 27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465) * (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) = (258542089613381459795899326033618160006424186677866756856672033262476270865084895755567755957336791301309103708007280975878933939968455683012973949 : Int) * 27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 * 18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) = N3.frac (258542089613381459795899326033618160006424186677866756856672033262476270865084895755567755957336791301309103708007280975878933939968455683012973949) (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G036082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((258542089613381459795899326033618160006424186677866756856672033262476270865084895755567755957336791301309103708007280975878933939968455683012973949 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320) * (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 : Int) = (90995211200882179751646398344239762374959234187430610844072168316982193999619470773604908026691558693922755895179672363478913809917697575902737580573157609298669 : Int) * 1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) + ((q11EdgeS003G036082P04LogK : Rat) * L2.lo)) = N3.frac (90995211200882179751646398344239762374959234187430610844072168316982193999619470773604908026691558693922755895179672363478913809917697575902737580573157609298669) (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7052364546009662485283450953522271956914992104951524712665563537505933076260741950815581010698917179258496809180809840578008 : Int) * 18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 + (92846484950528864199372049735492285894374677600023799943690884644699760971590105734134047217920838878567901419857979434045086977788437 : Int) * 27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465) * (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) = (258542089623594573140457501095549085477328338126247971392674651256282268176001869462442667588091536495280395984649750132063311677713415250569702019 : Int) * 27374425495511312892328837174822653103889688541286071628507657699094944548262805201455889953343705337850219638243724807415465 * 18246468641937161199246821349213692026057761965181200224138425962113815749534826191276991864334954380068887027774810597981477435107770750755405824 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) = N3.frac (258542089623594573140457501095549085477328338126247971392674651256282268176001869462442667588091536495280395984649750132063311677713415250569702019) (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1422608468048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((258542089623594573140457501095549085477328338126247971392674651256282268176001869462442667588091536495280395984649750132063311677713415250569702019 : Int) * 1422608468048 + (1 : Int) * 1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320) * (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) = (258542089624300006713957559197572538626989772104334926008733348996830791282620921836245001039812366928897513066290914077819354171263855173327497859 : Int) * 1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 * 1422608468048 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) + ((q11EdgeS003G036082P04LogUp - q11EdgeS003G036082P04LogDown) / q11EdgeS003G036082P04LogDown)) = N3.frac (258542089624300006713957559197572538626989772104334926008733348996830791282620921836245001039812366928897513066290914077819354171263855173327497859) (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G036082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((258542089624300006713957559197572538626989772104334926008733348996830791282620921836245001039812366928897513066290914077819354171263855173327497859 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320) * (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 : Int) = (90995211201923453528564980205665250130403203971277935426505343655959958742457723747980967077127577739572155071855664908878027371340333042783870199375316669900051 : Int) * 1003555775306543865958575174206753061433176908084966012327613427916259866224415440520234552538422490903788786527614582888981258930927391291547320320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) + ((q11EdgeS003G036082P04LogUp - q11EdgeS003G036082P04LogDown) / q11EdgeS003G036082P04LogDown)) + ((q11EdgeS003G036082P04LogK : Rat) * L2.hi)) = N3.frac (90995211201923453528564980205665250130403203971277935426505343655959958742457723747980967077127577739572155071855664908878027371340333042783870199375316669900051) (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1045386199662 : Int) * 95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 ≤ (90995211200882179751646398344239762374959234187430610844072168316982193999619470773604908026691558693922755895179672363478913809917697575902737580573157609298669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79069177999447022786470027563701938281533200783379316284479716557781759463190788743178127299925558190907289170227069483161389147856947550176478052180185940230144 rfl
  have hInt114 : (90995211200882179751646398344239762374959234187430610844072168316982193999619470773604908026691558693922755895179672363478913809917697575902737580573157609298669 : Int) * 1099511627776 < ((1045386199662 : Int)+1) * 95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16637358799654221754562303350485785014935239089835978775450458071072979365889358095986087076373583779134823802758635214350403886785023207455521947819814059769855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) + ((q11EdgeS003G036082P04LogK : Rat) * L2.lo))) = N3.frac (1045386199662) 1099511627776 := root129_rdn_cert (1045386199662 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1045386199675 : Int)-1) * 95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 < (90995211201923453528564980205665250130403203971277935426505343655959958742457723747980967077127577739572155071855664908878027371340333042783870199375316669900051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75483361830445528171528162316405081325242645798515887269180313279594459650523331182011738207644794293816710026619544620298353214497162060284090077272738235416575 rfl
  have hInt118 : (90995211201923453528564980205665250130403203971277935426505343655959958742457723747980967077127577739572155071855664908878027371340333042783870199375316669900051 : Int) * 1099511627776 ≤ (1045386199675 : Int) * 95706536799101244541032330914187723296468439873215295059930174628854738829080146839164214376299141970042112972985704697511793034641970757632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20223174968655716369504168597782641971225794074699407790749861349260279178556815657152476168654347676225402946366160077213439820144808697347909922727261764583424 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) + ((q11EdgeS003G036082P04LogUp - q11EdgeS003G036082P04LogDown) / q11EdgeS003G036082P04LogDown)) + ((q11EdgeS003G036082P04LogK : Rat) * L2.hi))) = N3.frac (1045386199675) 1099511627776 := root129_rup_cert (1045386199675 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G036082P04LogPositive.lo = N3.frac (522693099831) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G036082P04LogPositive.hi = N3.frac (1045386199675) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1045386199662 : Int) * 549755813888 = (522693099831 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) + ((q11EdgeS003G036082P04LogK : Rat) * L2.lo))) = q11EdgeS003G036082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1045386199675 : Int) * 1099511627776 = (1045386199675 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P04LogY * q11EdgeS003G036082P04LogP6) / ((1 : Rat) - (q11EdgeS003G036082P04LogY ^ 2))))) + ((q11EdgeS003G036082P04LogUp - q11EdgeS003G036082P04LogDown) / q11EdgeS003G036082P04LogDown)) + ((q11EdgeS003G036082P04LogK : Rat) * L2.hi))) = q11EdgeS003G036082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G036082P04LogValue : QI := ⟨((522693099831 : Rat) / 549755813888), ((1045386199675 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P04LogValue_exact : logI q11EdgeS003G036082P04LogArgument = q11EdgeS003G036082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P04LogArgument q11EdgeS003G036082P04LogK q11EdgeS003G036082P04LogPositive q11EdgeS003G036082P04LogValue q11EdgeS003G036082P04LogK_exact q11EdgeS003G036082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P04LogArgument = N3.frac (17475596124920719767017249327518361990201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (17475596124920719767017249327518361990201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17475596124920719767017249327518361990200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P04LogPositive.lo = N3.frac (522693099831) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G036082P04LogPositive.hi = N3.frac (1045386199675) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082P04LogValue.lo = N3.frac (522693099831) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G036082P04LogValue.hi = N3.frac (1045386199675) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (522693099831 : Int) * 549755813888 = (522693099831 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G036082P04LogPositive.lo = q11EdgeS003G036082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1045386199675 : Int) * 1099511627776 = (1045386199675 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082P04LogPositive.hi = q11EdgeS003G036082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P04AtanMagnitude : Rat := ((125757287514068009899 : Rat) / 40751696431250000000)
def q11EdgeS003G036082P04AtanReduced : Rat := ((40751696431250000000 : Rat) / 125757287514068009899)
def q11EdgeS003G036082P04AtanRatio : Rat := ((37249498210931990101 : Rat) / 543780846487522039596)
def q11EdgeS003G036082P04AtanDown : Rat := ((9414697271 : Rat) / 137438953472)
def q11EdgeS003G036082P04AtanUp : Rat := ((75317578169 : Rat) / 1099511627776)
def q11EdgeS003G036082P04AtanIndex : Nat := 1
theorem q11EdgeS003G036082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P04AtanArgument = q11EdgeS003G036082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P04AtanArgument = N3.frac (125757287514068009899) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (125757287514068009899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125757287514068009899 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P04AtanMagnitude = N3.frac (125757287514068009899) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125757287514068009899 : Int) * 40751696431250000000 = (125757287514068009899 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082P04AtanArgument = q11EdgeS003G036082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P04AtanMagnitude = q11EdgeS003G036082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P04AtanMagnitude = N3.frac (125757287514068009899) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (125757287514068009899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85005591082818009898 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (125757287514068009899 : Int) = (40751696431250000000 : Int) * 1 * (125757287514068009899 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P04AtanMagnitude) = N3.frac (40751696431250000000) (125757287514068009899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P04AtanReduced = N3.frac (40751696431250000000) (125757287514068009899) := rfl
  have hInt14 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 125757287514068009899 = (40751696431250000000 : Int) * 125757287514068009899 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P04AtanMagnitude) = q11EdgeS003G036082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P04AtanIndex_exact : atIdx q11EdgeS003G036082P04AtanReduced = q11EdgeS003G036082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P04AtanReduced = N3.frac (40751696431250000000) (125757287514068009899) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (125757287514068009899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125757287514068009898 rfl
  have hInt12 : (1 : Int) * 125757287514068009899 ≤ (40751696431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200256283935931990101 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (125757287514068009899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125757287514068009898 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40751696431250000000 : Int) * 8 < (3 : Int) * 125757287514068009899 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51258291092204029696 rfl
  have hBridge25 : q11EdgeS003G036082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082P04AtanIndex]
theorem q11EdgeS003G036082P04AtanRatio_exact : (q11EdgeS003G036082P04AtanReduced - (q11EdgeS003G036082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P04AtanReduced * ((q11EdgeS003G036082P04AtanIndex : Rat) / 4)) = q11EdgeS003G036082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P04AtanReduced = N3.frac (40751696431250000000) (125757287514068009899) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (503029150056272039596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 4 - (1 : Int) * 125757287514068009899) * (503029150056272039596 : Int) = (37249498210931990101 : Int) * 125757287514068009899 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082P04AtanReduced - ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (37249498210931990101) (503029150056272039596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (1 : Int) * (125757287514068009899 : Int) = (10187924107812500000 : Int) * 125757287514068009899 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082P04AtanReduced * ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (10187924107812500000) (125757287514068009899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 125757287514068009899 + (10187924107812500000 : Int) * 1) * (125757287514068009899 : Int) = (135945211621880509899 : Int) * 1 * 125757287514068009899 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P04AtanReduced * ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (135945211621880509899) (125757287514068009899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (503029150056272039596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125757287514068009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (543780846487522039596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135945211621880509899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37249498210931990101 : Int) * 125757287514068009899 * (543780846487522039596 : Int) = (37249498210931990101 : Int) * 503029150056272039596 * (135945211621880509899 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P04AtanReduced - ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P04AtanReduced * ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37249498210931990101) (543780846487522039596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P04AtanRatio = N3.frac (37249498210931990101) (543780846487522039596) := rfl
  have hInt35 : (543780846487522039596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (543780846487522039596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37249498210931990101 : Int) * 543780846487522039596 = (37249498210931990101 : Int) * 543780846487522039596 := rfl
  have hBridge38 : ((q11EdgeS003G036082P04AtanReduced - ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P04AtanReduced * ((q11EdgeS003G036082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P04AtanDown_exact : rdn q11EdgeS003G036082P04AtanRatio = q11EdgeS003G036082P04AtanDown := by
  have hBridge1 : q11EdgeS003G036082P04AtanRatio = N3.frac (37249498210931990101) (543780846487522039596) := rfl
  have hInt2 : 0 < (543780846487522039596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75317578168 : Int) * 543780846487522039596 ≤ (37249498210931990101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155882780087107505248 rfl
  have hInt4 : (37249498210931990101 : Int) * 1099511627776 < ((75317578168 : Int)+1) * 543780846487522039596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387898066400414534347 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P04AtanRatio) = N3.frac (75317578168) 1099511627776 := root129_rdn_cert (75317578168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75317578168 : Int) * 137438953472 = (9414697271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P04AtanRatio) = q11EdgeS003G036082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P04AtanUp_exact : rup q11EdgeS003G036082P04AtanRatio = q11EdgeS003G036082P04AtanUp := by
  have hBridge1 : q11EdgeS003G036082P04AtanRatio = N3.frac (37249498210931990101) (543780846487522039596) := rfl
  have hInt2 : 0 < (543780846487522039596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75317578169 : Int)-1) * 543780846487522039596 < (37249498210931990101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155882780087107505247 rfl
  have hInt4 : (37249498210931990101 : Int) * 1099511627776 ≤ (75317578169 : Int) * 543780846487522039596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387898066400414534348 rfl
  have hBridge5 : (rup q11EdgeS003G036082P04AtanRatio) = N3.frac (75317578169) 1099511627776 := root129_rup_cert (75317578169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P04AtanUp = N3.frac (75317578169) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75317578169 : Int) * 1099511627776 = (75317578169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P04AtanRatio) = q11EdgeS003G036082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P04AtanH0 : Rat := ((1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131 : Rat) / (495 * 2 ^ 370))
def q11EdgeS003G036082P04AtanH1 : Rat := ((20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589 : Rat) / (495 * 2 ^ 296))
def q11EdgeS003G036082P04AtanH2 : Rat := ((665030360660925735687397458826107045043327667514849734946915416831011 : Rat) / (495 * 2 ^ 222))
def q11EdgeS003G036082P04AtanH3 : Rat := ((35195954510529481538095346855478952902725036959 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G036082P04AtanH4 : Rat := ((206986396523923215775655 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G036082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P04AtanP1 : Rat := ((88636524704574847441 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G036082P04AtanP2 : Rat := ((7856433511704707246426785814508424248481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G036082P04AtanP3 : Rat := ((696366963050064007700585711083255301735924059326805650987121 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G036082P04AtanP4 : Rat := ((61723547523836758374040482465413251143272581616940949496401098913511469630807361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G036082P04AtanP5 : Rat := ((5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G036082P04AtanP6 : Rat := ((484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G036082P04AtanH6_exact : hsum (-q11EdgeS003G036082P04AtanDown ^ 2) 6 0 = q11EdgeS003G036082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge8 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (-88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P04AtanH5_exact : hsum (-q11EdgeS003G036082P04AtanDown ^ 2) 5 1 = q11EdgeS003G036082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge8 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (-88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-88636524704574847441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH6)) = q11EdgeS003G036082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P04AtanDown ^ 2) 5 0 q11EdgeS003G036082P04AtanH6 q11EdgeS003G036082P04AtanH5 q11EdgeS003G036082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b274dc567add260d : q11EdgeS003G036082P04AtanH4 = N3.frac (206986396523923215775655) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanH4_exact : hsum (-q11EdgeS003G036082P04AtanDown ^ 2) 4 2 = q11EdgeS003G036082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge8 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (-88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P04AtanH4 = N3.frac (206986396523923215775655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b274dc567add260d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-88636524704574847441 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-88636524704574847441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH5) = N3.frac (-88636524704574847441) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-88636524704574847441 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206986396523923215775655 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH5)) = N3.frac (206986396523923215775655) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206986396523923215775655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206986396523923215775655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH5)) = q11EdgeS003G036082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P04AtanDown ^ 2) 4 1 q11EdgeS003G036082P04AtanH5 q11EdgeS003G036082P04AtanH4 q11EdgeS003G036082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04f2ac7d24da6cc9 : q11EdgeS003G036082P04AtanH3 = N3.frac (35195954510529481538095346855478952902725036959) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanH3_exact : hsum (-q11EdgeS003G036082P04AtanDown ^ 2) 3 3 = q11EdgeS003G036082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge8 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (-88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P04AtanH3 = N3.frac (35195954510529481538095346855478952902725036959) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_04f2ac7d24da6cc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P04AtanH4 = N3.frac (206986396523923215775655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b274dc567add260d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-88636524704574847441 : Int) * (206986396523923215775655 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-18346554849003645442461555485150246106848855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH4) = N3.frac (-18346554849003645442461555485150246106848855) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-18346554849003645442461555485150246106848855 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35195954510529481538095346855478952902725036959 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH4)) = N3.frac (35195954510529481538095346855478952902725036959) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35195954510529481538095346855478952902725036959 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35195954510529481538095346855478952902725036959 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH4)) = q11EdgeS003G036082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P04AtanDown ^ 2) 3 2 q11EdgeS003G036082P04AtanH4 q11EdgeS003G036082P04AtanH3 q11EdgeS003G036082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f9aa28b17549ac63 : q11EdgeS003G036082P04AtanH2 = N3.frac (665030360660925735687397458826107045043327667514849734946915416831011) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanH2_exact : hsum (-q11EdgeS003G036082P04AtanDown ^ 2) 2 4 = q11EdgeS003G036082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge8 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (-88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P04AtanH2 = N3.frac (665030360660925735687397458826107045043327667514849734946915416831011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f9aa28b17549ac63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P04AtanH3 = N3.frac (35195954510529481538095346855478952902725036959) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_04f2ac7d24da6cc9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-88636524704574847441 : Int) * (35195954510529481538095346855478952902725036959 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-445663870210519846122232915525762825838331388605886792079787367417 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH3) = N3.frac (-445663870210519846122232915525762825838331388605886792079787367417) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-445663870210519846122232915525762825838331388605886792079787367417 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (665030360660925735687397458826107045043327667514849734946915416831011 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH3)) = N3.frac (665030360660925735687397458826107045043327667514849734946915416831011) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (665030360660925735687397458826107045043327667514849734946915416831011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (665030360660925735687397458826107045043327667514849734946915416831011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH3)) = q11EdgeS003G036082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P04AtanDown ^ 2) 2 3 q11EdgeS003G036082P04AtanH3 q11EdgeS003G036082P04AtanH2 q11EdgeS003G036082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a667dff486eb85b : q11EdgeS003G036082P04AtanH1 = N3.frac (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanH1_exact : hsum (-q11EdgeS003G036082P04AtanDown ^ 2) 1 5 = q11EdgeS003G036082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge8 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (-88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P04AtanH1 = N3.frac (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8a667dff486eb85b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P04AtanH2 = N3.frac (665030360660925735687397458826107045043327667514849734946915416831011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f9aa28b17549ac63
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-88636524704574847441 : Int) * (665030360660925735687397458826107045043327667514849734946915416831011 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-58945979992014464739778619508558002743287444050881905462265530672174126493004499002792851 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH2) = N3.frac (-58945979992014464739778619508558002743287444050881905462265530672174126493004499002792851) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-58945979992014464739778619508558002743287444050881905462265530672174126493004499002792851 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH2)) = N3.frac (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH2)) = q11EdgeS003G036082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P04AtanDown ^ 2) 1 4 q11EdgeS003G036082P04AtanH2 q11EdgeS003G036082P04AtanH1 q11EdgeS003G036082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8133478dea1c709 : q11EdgeS003G036082P04AtanH0 = N3.frac (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanH0_exact : hsum (-q11EdgeS003G036082P04AtanDown ^ 2) 0 6 = q11EdgeS003G036082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge8 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (-88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P04AtanH0 = N3.frac (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8133478dea1c709
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P04AtanH1 = N3.frac (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8a667dff486eb85b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-88636524704574847441 : Int) * (20947987525957373299903567542213154283099980365629085679222932853294883027316405283513492589 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-1856756813855646456771249082389640103796166710596175618567708231632276157066752255663266978456766029359759114749 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH1) = N3.frac (-1856756813855646456771249082389640103796166710596175618567708231632276157066752255663266978456766029359759114749) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-1856756813855646456771249082389640103796166710596175618567708231632276157066752255663266978456766029359759114749 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH1)) = N3.frac (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P04AtanDown ^ 2)) * q11EdgeS003G036082P04AtanH1)) = q11EdgeS003G036082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P04AtanDown ^ 2) 0 5 q11EdgeS003G036082P04AtanH1 q11EdgeS003G036082P04AtanH0 q11EdgeS003G036082P04AtanH1_exact hBridge33
theorem q11EdgeS003G036082P04AtanP0_exact : (q11EdgeS003G036082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_caa3e1f90366cbe9 : q11EdgeS003G036082P04AtanP1 = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanP1_exact : (q11EdgeS003G036082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P04AtanP1 = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_caa3e1f90366cbe9
  have hBridge2 : q11EdgeS003G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge10 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (88636524704574847441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04AtanP0 * (q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88636524704574847441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (88636524704574847441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P04AtanP0 * (q11EdgeS003G036082P04AtanDown ^ 2)) = q11EdgeS003G036082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04AtanDown ^ 2) 0 q11EdgeS003G036082P04AtanP0 q11EdgeS003G036082P04AtanP1 q11EdgeS003G036082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_157f14182c15ae87 : q11EdgeS003G036082P04AtanP2 = N3.frac (7856433511704707246426785814508424248481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanP2_exact : (q11EdgeS003G036082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P04AtanP2 = N3.frac (7856433511704707246426785814508424248481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_157f14182c15ae87
  have hBridge2 : q11EdgeS003G036082P04AtanP1 = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_caa3e1f90366cbe9
  have hBridge3 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge10 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88636524704574847441 : Int) * (88636524704574847441 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7856433511704707246426785814508424248481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04AtanP1 * (q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (7856433511704707246426785814508424248481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7856433511704707246426785814508424248481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7856433511704707246426785814508424248481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P04AtanP1 * (q11EdgeS003G036082P04AtanDown ^ 2)) = q11EdgeS003G036082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04AtanDown ^ 2) 1 q11EdgeS003G036082P04AtanP1 q11EdgeS003G036082P04AtanP2 q11EdgeS003G036082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b7ff0fc2208679f : q11EdgeS003G036082P04AtanP3 = N3.frac (696366963050064007700585711083255301735924059326805650987121) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanP3_exact : (q11EdgeS003G036082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P04AtanP3 = N3.frac (696366963050064007700585711083255301735924059326805650987121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1b7ff0fc2208679f
  have hBridge2 : q11EdgeS003G036082P04AtanP2 = N3.frac (7856433511704707246426785814508424248481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_157f14182c15ae87
  have hBridge3 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge10 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7856433511704707246426785814508424248481 : Int) * (88636524704574847441 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (696366963050064007700585711083255301735924059326805650987121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04AtanP2 * (q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (696366963050064007700585711083255301735924059326805650987121) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696366963050064007700585711083255301735924059326805650987121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (696366963050064007700585711083255301735924059326805650987121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P04AtanP2 * (q11EdgeS003G036082P04AtanDown ^ 2)) = q11EdgeS003G036082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04AtanDown ^ 2) 2 q11EdgeS003G036082P04AtanP2 q11EdgeS003G036082P04AtanP3 q11EdgeS003G036082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5e401a172fc392ff : q11EdgeS003G036082P04AtanP4 = N3.frac (61723547523836758374040482465413251143272581616940949496401098913511469630807361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanP4_exact : (q11EdgeS003G036082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P04AtanP4 = N3.frac (61723547523836758374040482465413251143272581616940949496401098913511469630807361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5e401a172fc392ff
  have hBridge2 : q11EdgeS003G036082P04AtanP3 = N3.frac (696366963050064007700585711083255301735924059326805650987121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1b7ff0fc2208679f
  have hBridge3 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge10 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696366963050064007700585711083255301735924059326805650987121 : Int) * (88636524704574847441 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (61723547523836758374040482465413251143272581616940949496401098913511469630807361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04AtanP3 * (q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (61723547523836758374040482465413251143272581616940949496401098913511469630807361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61723547523836758374040482465413251143272581616940949496401098913511469630807361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (61723547523836758374040482465413251143272581616940949496401098913511469630807361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P04AtanP3 * (q11EdgeS003G036082P04AtanDown ^ 2)) = q11EdgeS003G036082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04AtanDown ^ 2) 3 q11EdgeS003G036082P04AtanP3 q11EdgeS003G036082P04AtanP4 q11EdgeS003G036082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00622ba04a0aa127 : q11EdgeS003G036082P04AtanP5 = N3.frac (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanP5_exact : (q11EdgeS003G036082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P04AtanP5 = N3.frac (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_00622ba04a0aa127
  have hBridge2 : q11EdgeS003G036082P04AtanP4 = N3.frac (61723547523836758374040482465413251143272581616940949496401098913511469630807361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5e401a172fc392ff
  have hBridge3 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge10 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61723547523836758374040482465413251143272581616940949496401098913511469630807361 : Int) * (88636524704574847441 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04AtanP4 * (q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P04AtanP4 * (q11EdgeS003G036082P04AtanDown ^ 2)) = q11EdgeS003G036082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04AtanDown ^ 2) 4 q11EdgeS003G036082P04AtanP4 q11EdgeS003G036082P04AtanP5 q11EdgeS003G036082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ea943660033b217 : q11EdgeS003G036082P04AtanP6 = N3.frac (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanP6_exact : (q11EdgeS003G036082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P04AtanP6 = N3.frac (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3ea943660033b217
  have hBridge2 : q11EdgeS003G036082P04AtanP5 = N3.frac (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_00622ba04a0aa127
  have hBridge3 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9414697271 : Int) * (9414697271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (88636524704574847441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P04AtanDown ^ 2) = (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanDown) := pow_two q11EdgeS003G036082P04AtanDown
  have hBridge10 : (q11EdgeS003G036082P04AtanDown ^ 2) = N3.frac (88636524704574847441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5470960744950556485827437543394732952705284602323043302854934510006323347738422361382964970234813201 : Int) * (88636524704574847441 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P04AtanP5 * (q11EdgeS003G036082P04AtanDown ^ 2)) = N3.frac (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P04AtanP5 * (q11EdgeS003G036082P04AtanDown ^ 2)) = q11EdgeS003G036082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P04AtanDown ^ 2) 5 q11EdgeS003G036082P04AtanP5 q11EdgeS003G036082P04AtanP6 q11EdgeS003G036082P04AtanP5_exact hBridge19
def q11EdgeS003G036082P04AtanSeries : QI := ⟨((2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247 : Rat) / (6435 * 2 ^ 481)), ((2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS003G036082P04AtanShifted : QI := ⟨((1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639 : Rat) / (613689422607421875 * 2 ^ 481)), ((1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS003G036082P04AtanPositive : QI := ⟨((4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647 : Rat) / (613689422607421875 * 2 ^ 481)), ((4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS003G036082P04AtanValue : QI := ⟨((1382551834973 : Rat) / 1099511627776), ((1382551834975 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0dde783f60a1d102 : q11EdgeS003G036082P04AtanSeries.lo = N3.frac (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fb1d5e4d659474c : q11EdgeS003G036082P04AtanSeries.hi = N3.frac (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanSeries_exact : atser q11EdgeS003G036082P04AtanRatio = q11EdgeS003G036082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P04AtanRatio q11EdgeS003G036082P04AtanDown q11EdgeS003G036082P04AtanUp q11EdgeS003G036082P04AtanH0 q11EdgeS003G036082P04AtanP6 q11EdgeS003G036082P04AtanSeries
    q11EdgeS003G036082P04AtanDown_exact q11EdgeS003G036082P04AtanUp_exact q11EdgeS003G036082P04AtanH0_exact q11EdgeS003G036082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P04AtanDown = N3.frac (9414697271) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G036082P04AtanUp = N3.frac (75317578169) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P04AtanH0 = N3.frac (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8133478dea1c709
  have hBridge7 : q11EdgeS003G036082P04AtanP6 = N3.frac (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3ea943660033b217
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9414697271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9414697271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (9414697271 : Int) * (1188572507542544940095848675818189512332389803680053000445543939418613834493025975567216481322814794163467441520131 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (11190050343146424763915245006654472493916571129614820740430024310555012994204337320704785683776126912649223649576929417262501 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanH0) = N3.frac (11190050343146424763915245006654472493916571129614820740430024310555012994204337320704785683776126912649223649576929417262501) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9414697271 : Int) * (484926947227569210998637374763528174625352610975898250382785260522455961705328380034973175420802819605393941041707868641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4565440406697756866752494476904792975976918673967513904652483097619790176884835605674112839192436582368007633605301968073649178711 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanP6) = N3.frac (4565440406697756866752494476904792975976918673967513904652483097619790176884835605674112839192436582368007633605301968073649178711) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4565440406697756866752494476904792975976918673967513904652483097619790176884835605674112839192436582368007633605301968073649178711 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4565440406697756866752494476904792975976918673967513904652483097619790176884835605674112839192436582368007633605301968073649178711 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanP6) / (13 : Rat)) = N3.frac (4565440406697756866752494476904792975976918673967513904652483097619790176884835605674112839192436582368007633605301968073649178711) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((11190050343146424763915245006654472493916571129614820740430024310555012994204337320704785683776126912649223649576929417262501 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4565440406697756866752494476904792975976918673967513904652483097619790176884835605674112839192436582368007633605301968073649178711 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanH0) - ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanP6) / (13 : Rat))) = N3.frac (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((11190050343146424763915245006654472493916571129614820740430024310555012994204337320704785683776126912649223649576929417262501 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4565440406697756866752494476904792975976918673967513904652483097619790176884835605674112839192436582368007633605301968073649178711 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2747862971469131979042501029045622230098319152077666263517584580234070791187523154429533875971859955165106161929516773076601376114302594996908974137 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanH0) + ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanP6) / (13 : Rat))) = N3.frac (2747862971469131979042501029045622230098319152077666263517584580234070791187523154429533875971859955165106161929516773076601376114302594996908974137) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75317578169 : Int) * 137438953472 - (9414697271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G036082P04AtanUp - q11EdgeS003G036082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2747862971469131979042501029045622230098319152077666263517584580234070791187523154429533875971859955165106161929516773076601376114302594996908974137 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanH0) + ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P04AtanUp - q11EdgeS003G036082P04AtanDown)) = N3.frac (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082P04AtanSeries.lo = N3.frac (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0dde783f60a1d102
  have hBridge52 : q11EdgeS003G036082P04AtanSeries.hi = N3.frac (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fb1d5e4d659474c
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanH0) - ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanP6) / (13 : Rat))) = q11EdgeS003G036082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanH0) + ((q11EdgeS003G036082P04AtanDown * q11EdgeS003G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P04AtanUp - q11EdgeS003G036082P04AtanDown)) = q11EdgeS003G036082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1380d00ae4f9d5b6 : q11EdgeS003G036082P04AtanShifted.lo = N3.frac (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b89f6ea032d16b10 : q11EdgeS003G036082P04AtanShifted.hi = N3.frac (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanShifted_exact : atanS q11EdgeS003G036082P04AtanReduced = q11EdgeS003G036082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P04AtanReduced q11EdgeS003G036082P04AtanRatio q11EdgeS003G036082P04AtanIndex q11EdgeS003G036082P04AtanSeries q11EdgeS003G036082P04AtanShifted
    q11EdgeS003G036082P04AtanIndex_exact q11EdgeS003G036082P04AtanRatio_exact q11EdgeS003G036082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P04AtanSeries.lo = N3.frac (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0dde783f60a1d102
  have hBridge9 : q11EdgeS003G036082P04AtanSeries.hi = N3.frac (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fb1d5e4d659474c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2747862971469127459256498398266324145128787016332620046368097352395305185229256510837258759984610337793395361417300228749044106865354202084222050247 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082P04AtanSeries.lo) = N3.frac (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2747862971505672660220955953582223001221438755035210655361513421780253521122893574890547279382829013066223884932512920158916398419008025945972531257 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082P04AtanSeries.hi) = N3.frac (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P04AtanShifted.lo = N3.frac (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1380d00ae4f9d5b6
  have hBridge21 : q11EdgeS003G036082P04AtanShifted.hi = N3.frac (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b89f6ea032d16b10
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082P04AtanSeries.lo) = q11EdgeS003G036082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082P04AtanSeries.hi) = q11EdgeS003G036082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d2a8ccfc88fbf58e : q11EdgeS003G036082P04AtanPositive.lo = N3.frac (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89a136a63283a742 : q11EdgeS003G036082P04AtanPositive.hi = N3.frac (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P04AtanPositive_exact : atanP q11EdgeS003G036082P04AtanMagnitude = q11EdgeS003G036082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P04AtanMagnitude q11EdgeS003G036082P04AtanReduced q11EdgeS003G036082P04AtanShifted q11EdgeS003G036082P04AtanPositive
    q11EdgeS003G036082P04AtanReduced_exact q11EdgeS003G036082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P04AtanMagnitude = N3.frac (125757287514068009899) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (125757287514068009899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85005591082818009898 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P04AtanShifted.lo = N3.frac (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1380d00ae4f9d5b6
  have hBridge24 : q11EdgeS003G036082P04AtanShifted.hi = N3.frac (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b89f6ea032d16b10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (1200709072440554012268112927161879015749262448820647403157342676329437168843071647022367686298759198632648329087804731581149973100291425307188947989279295942267113 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P04AtanShifted.hi) = N3.frac (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (1200709072437068790305678982173529816823441711802303791468405967347241820740811842850419674141753941757159551678435551402743616597689913319972064148338355041103639 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P04AtanShifted.lo) = N3.frac (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P04AtanPositive.lo = N3.frac (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2a8ccfc88fbf58e
  have hBridge46 : q11EdgeS003G036082P04AtanPositive.hi = N3.frac (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89a136a63283a742
  have hInt47 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P04AtanShifted.hi) = q11EdgeS003G036082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P04AtanShifted.lo) = q11EdgeS003G036082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P04AtanValue_exact : atanI q11EdgeS003G036082P04AtanArgument = q11EdgeS003G036082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P04AtanArgument q11EdgeS003G036082P04AtanMagnitude q11EdgeS003G036082P04AtanPositive q11EdgeS003G036082P04AtanValue
    q11EdgeS003G036082P04AtanMagnitude_exact q11EdgeS003G036082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P04AtanArgument = N3.frac (125757287514068009899) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (125757287514068009899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125757287514068009899 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P04AtanPositive.lo = N3.frac (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2a8ccfc88fbf58e
  have hBridge10 : q11EdgeS003G036082P04AtanPositive.hi = N3.frac (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89a136a63283a742
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1382551834973 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2647098492191817802464274146232745613524944996900756873984751005775728877784467909199429492941013875420876157077581936907693987069063910665527162418346217619587072 rfl
  have hInt13 : (4817904073187014073323788479390711195996394905867197939019833221347387207578642210656486285797947739282387284295901505078795539415439364534362858608256377158266647 : Int) * 1099511627776 < ((1382551834973 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1184469638546137292624794871886880465556061825313196021328259216695368522748291140306599592831227876138092635220973745910186209215462936400584837581653782380412927 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P04AtanPositive.lo) = N3.frac (1382551834973) 1099511627776 := root129_rdn_cert (1382551834973 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1382551834975 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2647572455594543246203943127682784469344543978594557008612870097560241220103884483153768036400296572974744227331189190211413671472462565375472668435782922672275455 rfl
  have hInt17 : (4817904073190499295305380265032750170397660987976139681104174964440652320157467065940789784957616791405406207134131894014996739879533654935669143430619952294760681 : Int) * 1099511627776 ≤ (1382551834975 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1183995675143411848885125890436841609736462843619395886700140124910856180428874566352261049371945178584224564967366492606466524812064281690639331564217077327724544 rfl
  have hBridge18 : (rup q11EdgeS003G036082P04AtanPositive.hi) = N3.frac (1382551834975) 1099511627776 := root129_rup_cert (1382551834975 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P04AtanValue.lo = N3.frac (1382551834973) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082P04AtanValue.hi = N3.frac (1382551834975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1382551834973 : Int) * 1099511627776 = (1382551834973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P04AtanPositive.lo) = q11EdgeS003G036082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1382551834975 : Int) * 1099511627776 = (1382551834975 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P04AtanPositive.hi) = q11EdgeS003G036082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P04 : EV := ⟨⟨((-197105086999 : Rat) / 1099511627776), ((-197105086987 : Rat) / 1099511627776)⟩, ⟨((522693099831 : Rat) / 1099511627776), ((1045386199675 : Rat) / 2199023255552)⟩, ⟨((1382551834973 : Rat) / 1099511627776), ((1382551834975 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082P04AtU_exact : edge q11EdgeS003G036082P04U q11EdgeS003G036082Y = q11EdgeS003G036082P04 := by
  refine q11Edge082_exact q11EdgeS003G036082P04U q11EdgeS003G036082Y q11EdgeS003G036082P04LogArgument q11EdgeS003G036082P04AtanArgument q11EdgeS003G036082P04LogValue q11EdgeS003G036082P04AtanValue q11EdgeS003G036082P04
    q11EdgeS003G036082P04LogArgument_exact q11EdgeS003G036082P04AtanArgument_exact q11EdgeS003G036082P04LogValue_exact q11EdgeS003G036082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P04U = N3.frac (125757287514068009899) (82178501983928005000) := rfl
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
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (125757287514068009899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125757287514068009899 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P04LogValue.lo = N3.frac (522693099831) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G036082P04LogValue.hi = N3.frac (1045386199675) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (522693099831 : Int) * (1099511627776 : Int) = (522693099831 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.lo) = N3.frac (522693099831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1045386199675 : Int) * (2199023255552 : Int) = (1045386199675 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.hi) = N3.frac (1045386199675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P04AtanValue.lo = N3.frac (1382551834973) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082P04AtanValue.hi = N3.frac (1382551834975) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((522693099831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-576818527945 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.lo) - (1 : Rat)) = N3.frac (-576818527945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (125757287514068009899 : Int) * (-576818527945 : Int) * (18071243696908385233588453376000 : Int) = (-14507826692444167589711373625511 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.lo) - (1 : Rat))) = N3.frac (-14507826692444167589711373625511) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1382551834973 : Int) * (1129452731056774077099278336 : Int) = (704266658491091788001328125 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.lo) = N3.frac (704266658491091788001328125) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14507826692444167589711373625511 : Int) * 1129452731056774077099278336 + (704266658491091788001328125 : Int) * 18071243696908385233588453376000) * (18071243696908385233588453376000 : Int) = (-3239560156586698981690123625511 : Int) * 18071243696908385233588453376000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.lo)) = N3.frac (-3239560156586698981690123625511) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1045386199675 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1153637055877 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1153637055877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (125757287514068009899 : Int) * (-1153637055877 : Int) * (180712436969083852335884533760000 : Int) = (-145078266922806831159430852126423 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.hi) - (1 : Rat))) = N3.frac (-145078266922806831159430852126423) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (1382551834975 : Int) * (1129452731056774077099278336 : Int) = (704266658492110580412109375 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.hi) = N3.frac (704266658492110580412109375) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-145078266922806831159430852126423 : Int) * 1129452731056774077099278336 + (704266658492110580412109375 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (-32395601564069138293493352126423 : Int) * 180712436969083852335884533760000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.hi)) = N3.frac (-32395601564069138293493352126423) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18071243696908385233588453376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-197105086999 : Int) * 18071243696908385233588453376000 ≤ (-3239560156586698981690123625511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12342813370429592530061008830464 rfl
  have hInt80 : (-3239560156586698981690123625511 : Int) * 1099511627776 < ((-197105086999 : Int)+1) * 18071243696908385233588453376000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5728430326478792703527444545535 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.lo))) = N3.frac (-197105086999) 1099511627776 := root129_rdn_cert (-197105086999 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-197105086987 : Int)-1) * 180712436969083852335884533760000 < (-32395601564069138293493352126423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112349982046137594730519044554751 rfl
  have hInt84 : (-32395601564069138293493352126423 : Int) * 1099511627776 ≤ (-197105086987 : Int) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68362454922946257605365489205248 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.hi))) = N3.frac (-197105086987) 1099511627776 := root129_rup_cert (-197105086987 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P04.g.lo = N3.frac (-197105086999) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-197105086999 : Int) * 1099511627776 = (-197105086999 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.lo))) = q11EdgeS003G036082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P04.g.hi = N3.frac (-197105086987) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-197105086987 : Int) * 1099511627776 = (-197105086987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P04AtanValue.hi))) = q11EdgeS003G036082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P04.l.lo = N3.frac (522693099831) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (522693099831 : Int) * 1099511627776 = (522693099831 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.lo) = q11EdgeS003G036082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P04.l.hi = N3.frac (1045386199675) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1045386199675 : Int) * 2199023255552 = (1045386199675 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P04LogValue.hi) = q11EdgeS003G036082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P04.a.lo = N3.frac (1382551834973) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1382551834973 : Int) * 1099511627776 = (1382551834973 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082P04AtanValue.lo = q11EdgeS003G036082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P04.a.hi = N3.frac (1382551834975) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1382551834975 : Int) * 1099511627776 = (1382551834975 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082P04AtanValue.hi = q11EdgeS003G036082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P04_exact : edge (q11EdgeS003G036082X - pinnedEdge 4) q11EdgeS003G036082Y = q11EdgeS003G036082P04 := by
  rw [q11EdgeS003G036082P04U_exact]
  exact q11EdgeS003G036082P04AtU_exact

end Li2Lean.P0.Q11Data
end
