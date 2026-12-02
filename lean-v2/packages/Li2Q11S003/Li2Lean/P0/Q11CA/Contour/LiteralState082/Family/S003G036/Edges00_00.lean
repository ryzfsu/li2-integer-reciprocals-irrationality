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
def q11EdgeS003G036082P00U : Rat := ((166846538506032012399 : Rat) / 82178501983928005000)
def q11EdgeS003G036082P00LogArgument : Rat := ((29498468173469577013937409396581689735201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082P00AtanArgument : Rat := ((166846538506032012399 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082P00U_exact : q11EdgeS003G036082X - pinnedEdge 0 = q11EdgeS003G036082P00U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (8 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (166846538506032012399 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 0) = N3.frac (166846538506032012399) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P00U = N3.frac (166846538506032012399) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (166846538506032012399 : Int) * 82178501983928005000 = (166846538506032012399 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 0) = q11EdgeS003G036082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P00LogArgument_exact : q11EdgeS003G036082P00U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P00LogArgument := by
  have hBridge1 : q11EdgeS003G036082P00U = N3.frac (166846538506032012399) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166846538506032012399 : Int) * (166846538506032012399 : Int) * (6753306188322459053755329023280025000000 : Int) = (27837767411444823027960846896581689735201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082P00U * q11EdgeS003G036082P00U) = N3.frac (27837767411444823027960846896581689735201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00U ^ 2) = (q11EdgeS003G036082P00U * q11EdgeS003G036082P00U) := pow_two q11EdgeS003G036082P00U
  have hBridge8 : (q11EdgeS003G036082P00U ^ 2) = N3.frac (27837767411444823027960846896581689735201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((27837767411444823027960846896581689735201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (29498468173469577013937409396581689735201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P00U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (29498468173469577013937409396581689735201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P00LogArgument = N3.frac (29498468173469577013937409396581689735201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29498468173469577013937409396581689735201 : Int) * 6753306188322459053755329023280025000000 = (29498468173469577013937409396581689735201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082P00U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P00AtanArgument_exact : q11EdgeS003G036082P00U / q11EdgeS003G036082Y = q11EdgeS003G036082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P00U = N3.frac (166846538506032012399) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166846538506032012399 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (166846538506032012399 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P00U / q11EdgeS003G036082Y) = N3.frac (166846538506032012399) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P00AtanArgument = N3.frac (166846538506032012399) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (166846538506032012399 : Int) * 40751696431250000000 = (166846538506032012399 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082P00U / q11EdgeS003G036082Y) = q11EdgeS003G036082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P00LogK : Int := 2
def q11EdgeS003G036082P00LogDown : Rat := ((1200667786039 : Rat) / 1099511627776)
def q11EdgeS003G036082P00LogUp : Rat := ((150083473255 : Rat) / 137438953472)
def q11EdgeS003G036082P00LogY : Rat := ((101156158263 : Rat) / 2300179413815)
theorem q11EdgeS003G036082P00LogK_exact : logRed q11EdgeS003G036082P00LogArgument = q11EdgeS003G036082P00LogK := by
  have hBridge1 : q11EdgeS003G036082P00LogArgument = N3.frac (29498468173469577013937409396581689735201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1939745559593290255043500124070471304801 : Int) * 29498468173469577013937409396581689735201 + (-8472816285634030106012959690454741811306 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P00LogArgument.num = (29498468173469577013937409396581689735201 : Int) ∧ q11EdgeS003G036082P00LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (1939745559593290255043500124070471304801) (-8472816285634030106012959690454741811306) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 29498468173469577013937409396581689735201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (29498468173469577013937409396581689735201 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 29498468173469577013937409396581689735201 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27013224753289836215021316093120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29498468173469577013937409396581689735201 : Int) * 1 * (27013224753289836215021316093120100000000 : Int) = (29498468173469577013937409396581689735201 : Int) * 6753306188322459053755329023280025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P00LogArgument / pow2z (2 : Int)) = N3.frac (29498468173469577013937409396581689735201) (27013224753289836215021316093120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27013224753289836215021316093120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27013224753289836215021316093120099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (29498468173469577013937409396581689735201 : Int) * 3 ≤ (4 : Int) * 27013224753289836215021316093120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19557494492750613818273036182735330794397 rfl
  have hBridge42 : (q11EdgeS003G036082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27013224753289836215021316093120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27013224753289836215021316093120099999999 rfl
  have hInt45 : (2 : Int) * 27013224753289836215021316093120100000000 ≤ (29498468173469577013937409396581689735201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34468955013829058611769596003504869205603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29498468173469577013937409396581689735201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G036082P00LogDown_exact : rdn (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK) = q11EdgeS003G036082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogArgument = N3.frac (29498468173469577013937409396581689735201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27013224753289836215021316093120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29498468173469577013937409396581689735201 : Int) * 1 * (27013224753289836215021316093120100000000 : Int) = (29498468173469577013937409396581689735201 : Int) * 6753306188322459053755329023280025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK) = N3.frac (29498468173469577013937409396581689735201) (27013224753289836215021316093120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27013224753289836215021316093120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1200667786039 : Int) * 27013224753289836215021316093120100000000 ≤ (29498468173469577013937409396581689735201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3644530237947295897539984177158016542976 rfl
  have hInt18 : (29498468173469577013937409396581689735201 : Int) * 1099511627776 < ((1200667786039 : Int)+1) * 27013224753289836215021316093120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23368694515342540317481331915962083457023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK)) = N3.frac (1200667786039) 1099511627776 := root129_rdn_cert (1200667786039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P00LogDown = N3.frac (1200667786039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1200667786039 : Int) * 1099511627776 = (1200667786039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK)) = q11EdgeS003G036082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P00LogUp_exact : rup (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK) = q11EdgeS003G036082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogArgument = N3.frac (29498468173469577013937409396581689735201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27013224753289836215021316093120100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29498468173469577013937409396581689735201 : Int) * 1 * (27013224753289836215021316093120100000000 : Int) = (29498468173469577013937409396581689735201 : Int) * 6753306188322459053755329023280025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK) = N3.frac (29498468173469577013937409396581689735201) (27013224753289836215021316093120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27013224753289836215021316093120100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1200667786040 : Int)-1) * 27013224753289836215021316093120100000000 < (29498468173469577013937409396581689735201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3644530237947295897539984177158016542975 rfl
  have hInt18 : (29498468173469577013937409396581689735201 : Int) * 1099511627776 ≤ (1200667786040 : Int) * 27013224753289836215021316093120100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23368694515342540317481331915962083457024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK)) = N3.frac (1200667786040) 1099511627776 := root129_rup_cert (1200667786040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P00LogUp = N3.frac (150083473255) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1200667786040 : Int) * 137438953472 = (150083473255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P00LogArgument / pow2z q11EdgeS003G036082P00LogK)) = q11EdgeS003G036082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P00LogY_exact : logCoordinate q11EdgeS003G036082P00LogDown = q11EdgeS003G036082P00LogY := by
  have hBridge1 : q11EdgeS003G036082P00LogDown = N3.frac (1200667786039) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1200667786039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (101156158263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P00LogDown - (1 : Rat)) = N3.frac (101156158263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1200667786039 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2300179413815 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P00LogDown + (1 : Rat)) = N3.frac (2300179413815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101156158263 : Int) * 1099511627776 * (2300179413815 : Int) = (101156158263 : Int) * 1099511627776 * (2300179413815 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P00LogDown - (1 : Rat)) / (q11EdgeS003G036082P00LogDown + (1 : Rat))) = N3.frac (101156158263) (2300179413815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P00LogDown = ((q11EdgeS003G036082P00LogDown - (1 : Rat)) / (q11EdgeS003G036082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P00LogDown = N3.frac (101156158263) (2300179413815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt23 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101156158263 : Int) * 2300179413815 = (101156158263 : Int) * 2300179413815 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P00LogDown = q11EdgeS003G036082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P00LogH0 : Rat := ((319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868 : Rat) / 319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125)
def q11EdgeS003G036082P00LogH1 : Rat := ((60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741 : Rat) / 181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375)
def q11EdgeS003G036082P00LogH2 : Rat := ((2283975476533353045503151981657327704098184824052619341830435851956101989088 : Rat) / 11404099525617115807330623462109437410027532166661474411166515016522473328125)
def q11EdgeS003G036082P00LogH3 : Rat := ((308385079932857344824075278207261166526921521567127 : Rat) / 2155448120463366570325054385818906659978844726998125)
def q11EdgeS003G036082P00LogH4 : Rat := ((58291171808312249069990996 : Rat) / 523791708238093384272568275)
def q11EdgeS003G036082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P00LogP1 : Rat := ((10232568354529103177169 : Rat) / 5290825335738317012854225)
def q11EdgeS003G036082P00LogP2 : Rat := ((104705455130110438169680679591742330202854561 : Rat) / 27992832733290474939286420595050735843881100350625)
def q11EdgeS003G036082P00LogP3 : Rat := ((1071405726710935011116415807389104984454133946079880450498322717809 : Rat) / 148105188644378127367930174832590096234123794372226940404759935279512640625)
def q11EdgeS003G036082P00LogP4 : Rat := ((10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721 : Rat) / 783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625)
def q11EdgeS003G036082P00LogP5 : Rat := ((112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849 : Rat) / 4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625)
def q11EdgeS003G036082P00LogP6 : Rat := ((1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481 : Rat) / 21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625)
theorem q11EdgeS003G036082P00LogH6_exact : hsum (q11EdgeS003G036082P00LogY ^ 2) 6 0 = q11EdgeS003G036082P00LogH6 := by
  have hBridge1 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt2 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge6 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge8 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P00LogH5_exact : hsum (q11EdgeS003G036082P00LogY ^ 2) 5 1 = q11EdgeS003G036082P00LogH5 := by
  have hBridge1 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt2 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge6 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge8 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232568354529103177169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5290825335738317012854225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH6)) = q11EdgeS003G036082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 5 0 q11EdgeS003G036082P00LogH6 q11EdgeS003G036082P00LogH5 q11EdgeS003G036082P00LogH6_exact hBridge32
theorem q11EdgeS003G036082P00LogH4_exact : hsum (q11EdgeS003G036082P00LogY ^ 2) 4 2 = q11EdgeS003G036082P00LogH4 := by
  have hBridge1 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt2 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge6 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge8 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogH4 = N3.frac (58291171808312249069990996) (523791708238093384272568275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58199078693121487141396475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232568354529103177169 : Int) * (1 : Int) * (58199078693121487141396475 : Int) = (10232568354529103177169 : Int) * 5290825335738317012854225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH5) = N3.frac (10232568354529103177169) (58199078693121487141396475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58199078693121487141396475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523791708238093384272568275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58199078693121487141396475 + (10232568354529103177169 : Int) * 9) * (523791708238093384272568275 : Int) = (58291171808312249069990996 : Int) * 9 * 58199078693121487141396475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH5)) = N3.frac (58291171808312249069990996) (523791708238093384272568275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523791708238093384272568275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523791708238093384272568275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58291171808312249069990996 : Int) * 523791708238093384272568275 = (58291171808312249069990996 : Int) * 523791708238093384272568275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH5)) = q11EdgeS003G036082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 4 1 q11EdgeS003G036082P00LogH5 q11EdgeS003G036082P00LogH4 q11EdgeS003G036082P00LogH5_exact hBridge32
theorem q11EdgeS003G036082P00LogH3_exact : hsum (q11EdgeS003G036082P00LogY ^ 2) 3 3 = q11EdgeS003G036082P00LogH3 := by
  have hBridge1 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt2 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge6 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge8 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogH3 = N3.frac (308385079932857344824075278207261166526921521567127) (2155448120463366570325054385818906659978844726998125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P00LogH4 = N3.frac (58291171808312249069990996) (523791708238093384272568275) := rfl
  have hInt19 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (523791708238093384272568275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307921160066195224332150626545558094282692103856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232568354529103177169 : Int) * (58291171808312249069990996 : Int) * (307921160066195224332150626545558094282692103856875 : Int) = (66274266666017213132093094529010320604202530036 : Int) * 5290825335738317012854225 * 523791708238093384272568275 := rfl
  have hBridge23 : ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH4) = N3.frac (66274266666017213132093094529010320604202530036) (307921160066195224332150626545558094282692103856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307921160066195224332150626545558094282692103856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2155448120463366570325054385818906659978844726998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307921160066195224332150626545558094282692103856875 + (66274266666017213132093094529010320604202530036 : Int) * 7) * (2155448120463366570325054385818906659978844726998125 : Int) = (308385079932857344824075278207261166526921521567127 : Int) * 7 * 307921160066195224332150626545558094282692103856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH4)) = N3.frac (308385079932857344824075278207261166526921521567127) (2155448120463366570325054385818906659978844726998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2155448120463366570325054385818906659978844726998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2155448120463366570325054385818906659978844726998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308385079932857344824075278207261166526921521567127 : Int) * 2155448120463366570325054385818906659978844726998125 = (308385079932857344824075278207261166526921521567127 : Int) * 2155448120463366570325054385818906659978844726998125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH4)) = q11EdgeS003G036082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 3 2 q11EdgeS003G036082P00LogH4 q11EdgeS003G036082P00LogH3 q11EdgeS003G036082P00LogH4_exact hBridge32
theorem q11EdgeS003G036082P00LogH2_exact : hsum (q11EdgeS003G036082P00LogY ^ 2) 2 4 = q11EdgeS003G036082P00LogH2 := by
  have hBridge1 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt2 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge6 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge8 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogH2 = N3.frac (2283975476533353045503151981657327704098184824052619341830435851956101989088) (11404099525617115807330623462109437410027532166661474411166515016522473328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P00LogH3 = N3.frac (308385079932857344824075278207261166526921521567127) (2155448120463366570325054385818906659978844726998125) := rfl
  have hInt19 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2155448120463366570325054385818906659978844726998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232568354529103177169 : Int) * (308385079932857344824075278207261166526921521567127 : Int) * (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) = (3155571409929884037027289235440222092678390720324459597132848651607323463 : Int) * 5290825335738317012854225 * 2155448120463366570325054385818906659978844726998125 := rfl
  have hBridge23 : ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH3) = N3.frac (3155571409929884037027289235440222092678390720324459597132848651607323463) (11404099525617115807330623462109437410027532166661474411166515016522473328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11404099525617115807330623462109437410027532166661474411166515016522473328125 + (3155571409929884037027289235440222092678390720324459597132848651607323463 : Int) * 5) * (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) = (2283975476533353045503151981657327704098184824052619341830435851956101989088 : Int) * 5 * 11404099525617115807330623462109437410027532166661474411166515016522473328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH3)) = N3.frac (2283975476533353045503151981657327704098184824052619341830435851956101989088) (11404099525617115807330623462109437410027532166661474411166515016522473328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2283975476533353045503151981657327704098184824052619341830435851956101989088 : Int) * 11404099525617115807330623462109437410027532166661474411166515016522473328125 = (2283975476533353045503151981657327704098184824052619341830435851956101989088 : Int) * 11404099525617115807330623462109437410027532166661474411166515016522473328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH3)) = q11EdgeS003G036082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 2 3 q11EdgeS003G036082P00LogH3 q11EdgeS003G036082P00LogH2 q11EdgeS003G036082P00LogH3_exact hBridge32
theorem q11EdgeS003G036082P00LogH1_exact : hsum (q11EdgeS003G036082P00LogY ^ 2) 1 5 = q11EdgeS003G036082P00LogH1 := by
  have hBridge1 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt2 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge6 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge8 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogH1 = N3.frac (60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741) (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P00LogH2 = N3.frac (2283975476533353045503151981657327704098184824052619341830435851956101989088) (11404099525617115807330623462109437410027532166661474411166515016522473328125) := rfl
  have hInt19 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11404099525617115807330623462109437410027532166661474411166515016522473328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60337098701416358519099754650870618352729187107392951741658159020908364261636237475334855341217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232568354529103177169 : Int) * (2283975476533353045503151981657327704098184824052619341830435851956101989088 : Int) * (60337098701416358519099754650870618352729187107392951741658159020908364261636237475334855341217578125 : Int) = (23370935183695716680134952873131639878861332637912444600354446476952063484072341007095061368731872 : Int) * 5290825335738317012854225 * 11404099525617115807330623462109437410027532166661474411166515016522473328125 := rfl
  have hBridge23 : ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH2) = N3.frac (23370935183695716680134952873131639878861332637912444600354446476952063484072341007095061368731872) (60337098701416358519099754650870618352729187107392951741658159020908364261636237475334855341217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60337098701416358519099754650870618352729187107392951741658159020908364261636237475334855341217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60337098701416358519099754650870618352729187107392951741658159020908364261636237475334855341217578125 + (23370935183695716680134952873131639878861332637912444600354446476952063484072341007095061368731872 : Int) * 3) * (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 : Int) = (60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741 : Int) * 3 * 60337098701416358519099754650870618352729187107392951741658159020908364261636237475334855341217578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH2)) = N3.frac (60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741) (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741 : Int) * 181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 = (60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741 : Int) * 181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH2)) = q11EdgeS003G036082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 1 4 q11EdgeS003G036082P00LogH2 q11EdgeS003G036082P00LogH1 q11EdgeS003G036082P00LogH2_exact hBridge32
theorem q11EdgeS003G036082P00LogH0_exact : hsum (q11EdgeS003G036082P00LogY ^ 2) 0 6 = q11EdgeS003G036082P00LogH0 := by
  have hBridge1 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt2 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge6 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge8 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P00LogH0 = N3.frac (319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868) (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P00LogH1 = N3.frac (60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741) (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375) := rfl
  have hInt19 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10232568354529103177169 : Int) * (60407211506967445669140159509490013272365771105306689075459222360339220452088454498356140525323773741 : Int) * (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) = (206040306950513794198171400823704706687564195584751178712987980935943263213875807208816231459169368941880745900923997639743 : Int) * 5290825335738317012854225 * 181011296104249075557299263952611855058187561322178855224974477062725092784908712426004566023652734375 := rfl
  have hBridge23 : ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH1) = N3.frac (206040306950513794198171400823704706687564195584751178712987980935943263213875807208816231459169368941880745900923997639743) (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 + (206040306950513794198171400823704706687564195584751178712987980935943263213875807208816231459169368941880745900923997639743 : Int) * 1) * (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) = (319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868 : Int) * 1 * 319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH1)) = N3.frac (319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868) (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868 : Int) * 319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 = (319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868 : Int) * 319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P00LogY ^ 2) * q11EdgeS003G036082P00LogH1)) = q11EdgeS003G036082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 0 5 q11EdgeS003G036082P00LogH1 q11EdgeS003G036082P00LogH0 q11EdgeS003G036082P00LogH1_exact hBridge32
theorem q11EdgeS003G036082P00LogP0_exact : (q11EdgeS003G036082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P00LogP0 := by
  have hBridge1 : q11EdgeS003G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P00LogP1_exact : (q11EdgeS003G036082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P00LogP1 := by
  have hBridge1 : q11EdgeS003G036082P00LogP1 = N3.frac (10232568354529103177169) (5290825335738317012854225) := rfl
  have hBridge2 : q11EdgeS003G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt4 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge8 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge10 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10232568354529103177169 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 1 * 5290825335738317012854225 := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogP0 * (q11EdgeS003G036082P00LogY ^ 2)) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10232568354529103177169 : Int) * 5290825335738317012854225 = (10232568354529103177169 : Int) * 5290825335738317012854225 := rfl
  have hBridge19 : (q11EdgeS003G036082P00LogP0 * (q11EdgeS003G036082P00LogY ^ 2)) = q11EdgeS003G036082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 0 q11EdgeS003G036082P00LogP0 q11EdgeS003G036082P00LogP1 q11EdgeS003G036082P00LogP0_exact hBridge19
theorem q11EdgeS003G036082P00LogP2_exact : (q11EdgeS003G036082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P00LogP2 := by
  have hBridge1 : q11EdgeS003G036082P00LogP2 = N3.frac (104705455130110438169680679591742330202854561) (27992832733290474939286420595050735843881100350625) := rfl
  have hBridge2 : q11EdgeS003G036082P00LogP1 = N3.frac (10232568354529103177169) (5290825335738317012854225) := rfl
  have hBridge3 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt4 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge8 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge10 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge9.trans hBridge8
  have hInt11 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27992832733290474939286420595050735843881100350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10232568354529103177169 : Int) * (10232568354529103177169 : Int) * (27992832733290474939286420595050735843881100350625 : Int) = (104705455130110438169680679591742330202854561 : Int) * 5290825335738317012854225 * 5290825335738317012854225 := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogP1 * (q11EdgeS003G036082P00LogY ^ 2)) = N3.frac (104705455130110438169680679591742330202854561) (27992832733290474939286420595050735843881100350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27992832733290474939286420595050735843881100350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27992832733290474939286420595050735843881100350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104705455130110438169680679591742330202854561 : Int) * 27992832733290474939286420595050735843881100350625 = (104705455130110438169680679591742330202854561 : Int) * 27992832733290474939286420595050735843881100350625 := rfl
  have hBridge19 : (q11EdgeS003G036082P00LogP1 * (q11EdgeS003G036082P00LogY ^ 2)) = q11EdgeS003G036082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 1 q11EdgeS003G036082P00LogP1 q11EdgeS003G036082P00LogP2 q11EdgeS003G036082P00LogP1_exact hBridge19
theorem q11EdgeS003G036082P00LogP3_exact : (q11EdgeS003G036082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P00LogP3 := by
  have hBridge1 : q11EdgeS003G036082P00LogP3 = N3.frac (1071405726710935011116415807389104984454133946079880450498322717809) (148105188644378127367930174832590096234123794372226940404759935279512640625) := rfl
  have hBridge2 : q11EdgeS003G036082P00LogP2 = N3.frac (104705455130110438169680679591742330202854561) (27992832733290474939286420595050735843881100350625) := rfl
  have hBridge3 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt4 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge8 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge10 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge9.trans hBridge8
  have hInt11 : (27992832733290474939286420595050735843881100350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148105188644378127367930174832590096234123794372226940404759935279512640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104705455130110438169680679591742330202854561 : Int) * (10232568354529103177169 : Int) * (148105188644378127367930174832590096234123794372226940404759935279512640625 : Int) = (1071405726710935011116415807389104984454133946079880450498322717809 : Int) * 27992832733290474939286420595050735843881100350625 * 5290825335738317012854225 := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogP2 * (q11EdgeS003G036082P00LogY ^ 2)) = N3.frac (1071405726710935011116415807389104984454133946079880450498322717809) (148105188644378127367930174832590096234123794372226940404759935279512640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148105188644378127367930174832590096234123794372226940404759935279512640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148105188644378127367930174832590096234123794372226940404759935279512640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1071405726710935011116415807389104984454133946079880450498322717809 : Int) * 148105188644378127367930174832590096234123794372226940404759935279512640625 = (1071405726710935011116415807389104984454133946079880450498322717809 : Int) * 148105188644378127367930174832590096234123794372226940404759935279512640625 := rfl
  have hBridge19 : (q11EdgeS003G036082P00LogP2 * (q11EdgeS003G036082P00LogY ^ 2)) = q11EdgeS003G036082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 2 q11EdgeS003G036082P00LogP2 q11EdgeS003G036082P00LogP3 q11EdgeS003G036082P00LogP2_exact hBridge19
theorem q11EdgeS003G036082P00LogP4_exact : (q11EdgeS003G036082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P00LogP4 := by
  have hBridge1 : q11EdgeS003G036082P00LogP4 = N3.frac (10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721) (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625) := rfl
  have hBridge2 : q11EdgeS003G036082P00LogP3 = N3.frac (1071405726710935011116415807389104984454133946079880450498322717809) (148105188644378127367930174832590096234123794372226940404759935279512640625) := rfl
  have hBridge3 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt4 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge8 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge10 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge9.trans hBridge8
  have hInt11 : (148105188644378127367930174832590096234123794372226940404759935279512640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1071405726710935011116415807389104984454133946079880450498322717809 : Int) * (10232568354529103177169 : Int) * (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 : Int) = (10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721 : Int) * 148105188644378127367930174832590096234123794372226940404759935279512640625 * 5290825335738317012854225 := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogP3 * (q11EdgeS003G036082P00LogY ^ 2)) = N3.frac (10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721) (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721 : Int) * 783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 = (10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721 : Int) * 783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 := rfl
  have hBridge19 : (q11EdgeS003G036082P00LogP3 * (q11EdgeS003G036082P00LogY ^ 2)) = q11EdgeS003G036082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 3 q11EdgeS003G036082P00LogP3 q11EdgeS003G036082P00LogP4 q11EdgeS003G036082P00LogP3_exact hBridge19
theorem q11EdgeS003G036082P00LogP5_exact : (q11EdgeS003G036082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P00LogP5 := by
  have hBridge1 : q11EdgeS003G036082P00LogP5 = N3.frac (112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849) (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625) := rfl
  have hBridge2 : q11EdgeS003G036082P00LogP4 = N3.frac (10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721) (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625) := rfl
  have hBridge3 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt4 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge8 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge10 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge9.trans hBridge8
  have hInt11 : (783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10963232334003570274540291643431488965730302775044103677899560651357999195684232918502721 : Int) * (10232568354529103177169 : Int) * (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 : Int) = (112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849 : Int) * 783598684433978682066230579881436601983495936459648723917638428842965769631639447731621497937890625 * 5290825335738317012854225 := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogP4 * (q11EdgeS003G036082P00LogY ^ 2)) = N3.frac (112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849) (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849 : Int) * 4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 = (112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849 : Int) * 4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 := rfl
  have hBridge19 : (q11EdgeS003G036082P00LogP4 * (q11EdgeS003G036082P00LogY ^ 2)) = q11EdgeS003G036082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 4 q11EdgeS003G036082P00LogP4 q11EdgeS003G036082P00LogP5 q11EdgeS003G036082P00LogP4_exact hBridge19
theorem q11EdgeS003G036082P00LogP6_exact : (q11EdgeS003G036082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P00LogP6 := by
  have hBridge1 : q11EdgeS003G036082P00LogP6 = N3.frac (1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481) (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625) := rfl
  have hBridge2 : q11EdgeS003G036082P00LogP5 = N3.frac (112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849) (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625) := rfl
  have hBridge3 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hInt4 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge8 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge10 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge9.trans hBridge8
  have hInt11 : (4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112182024244275172374239280594556339857275547956102945207426226251665985443618667627515478157549641127471576849 : Int) * (10232568354529103177169 : Int) * (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 : Int) = (1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481 : Int) * 4145883772654508785893718538013898857499706955833367848154243373426685200573109398774966114194570144719996316908807119140625 * 5290825335738317012854225 := rfl
  have hBridge15 : (q11EdgeS003G036082P00LogP5 * (q11EdgeS003G036082P00LogY ^ 2)) = N3.frac (1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481) (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481 : Int) * 21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 = (1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481 : Int) * 21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 := rfl
  have hBridge19 : (q11EdgeS003G036082P00LogP5 * (q11EdgeS003G036082P00LogY ^ 2)) = q11EdgeS003G036082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00LogY ^ 2) 5 q11EdgeS003G036082P00LogP5 q11EdgeS003G036082P00LogP6 q11EdgeS003G036082P00LogP5_exact hBridge19
def q11EdgeS003G036082P00LogPositive : QI := ⟨((101313546835 : Rat) / 68719476736), ((810508374681 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082P00LogPositive_exact : logPos q11EdgeS003G036082P00LogArgument q11EdgeS003G036082P00LogK = q11EdgeS003G036082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P00LogArgument q11EdgeS003G036082P00LogK q11EdgeS003G036082P00LogDown q11EdgeS003G036082P00LogUp q11EdgeS003G036082P00LogY q11EdgeS003G036082P00LogH0 q11EdgeS003G036082P00LogP6 q11EdgeS003G036082P00LogPositive
    q11EdgeS003G036082P00LogDown_exact q11EdgeS003G036082P00LogUp_exact q11EdgeS003G036082P00LogY_exact q11EdgeS003G036082P00LogH0_exact q11EdgeS003G036082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P00LogDown = N3.frac (1200667786039) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P00LogUp = N3.frac (150083473255) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G036082P00LogY = N3.frac (101156158263) (2300179413815) := rfl
  have hBridge7 : q11EdgeS003G036082P00LogH0 = N3.frac (319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868) (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125) := rfl
  have hBridge8 : q11EdgeS003G036082P00LogP6 = N3.frac (1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481) (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1200667786039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200667786038 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2300179413815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2300179413814 rfl
  have hInt15 : (0 : Int) * 2300179413815 ≤ (101156158263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101156158263 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G036082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101156158263 : Int) * (319439090801347690308014498827893916734164999794754075486589727734790703707343299512881207024441070512381597147879072171467868 : Int) * (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 : Int) = (32313231224489954454487025860733065040136138818393505777085719232890568915401159640797622184882828237867615342139564839362602728427193284 : Int) * 2300179413815 * 319233050494397176513816327427070212027477435599169324307876739753854760444129423705672390792981901143439716401978148173828125 := rfl
  have hBridge21 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0) = N3.frac (32313231224489954454487025860733065040136138818393505777085719232890568915401159640797622184882828237867615342139564839362602728427193284) (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (32313231224489954454487025860733065040136138818393505777085719232890568915401159640797622184882828237867615342139564839362602728427193284 : Int) * (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 : Int) = (64626462448979908908974051721466130080272277636787011554171438465781137830802319281595244369765656475735230684279129678725205456854386568 : Int) * 1 * 734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) = N3.frac (64626462448979908908974051721466130080272277636787011554171438465781137830802319281595244369765656475735230684279129678725205456854386568) (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (50454773346178235228739040124351548157414248225780442799593145178450535398903401899909377811348161005922887802431996110488834612057291385884552063968509521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101156158263 : Int) * (1147910231228986759953431687298298648345647295418084618719575060985328940471529336286545084398317730923906274763937399184548245760481 : Int) * (50454773346178235228739040124351548157414248225780442799593145178450535398903401899909377811348161005922887802431996110488834612057291385884552063968509521484375 : Int) = (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503 : Int) * 2300179413815 * 21935146903386831809053658459107692445572496254073228831443099121774641156940512690782377665059348659121104239379737529802136580234035019160400390625 := rfl
  have hBridge31 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) = N3.frac (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503) (50454773346178235228739040124351548157414248225780442799593145178450535398903401899909377811348161005922887802431996110488834612057291385884552063968509521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2300179413815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (101156158263 : Int) * (101156158263 : Int) * (5290825335738317012854225 : Int) = (10232568354529103177169 : Int) * 2300179413815 * 2300179413815 := rfl
  have hBridge36 : (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) = N3.frac (10232568354529103177169) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G036082P00LogY ^ 2) = (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogY) := pow_two q11EdgeS003G036082P00LogY
  have hBridge38 : (q11EdgeS003G036082P00LogY ^ 2) = N3.frac (10232568354529103177169) (5290825335738317012854225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5290825335738317012854225 - (10232568354529103177169 : Int) * 1) * (5290825335738317012854225 : Int) = (5280592767383787909677056 : Int) * 1 * 5290825335738317012854225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2)) = N3.frac (5280592767383787909677056) (5290825335738317012854225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (50454773346178235228739040124351548157414248225780442799593145178450535398903401899909377811348161005922887802431996110488834612057291385884552063968509521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5290825335738317012854225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50357192744983620956041746346518269779797395349546931932071931434056558379749159550695169047448139402988214330769140148898134417311670676244006332006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5280592767383787909677056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503 : Int) * 5290825335738317012854225 * (50357192744983620956041746346518269779797395349546931932071931434056558379749159550695169047448139402988214330769140148898134417311670676244006332006400000000000 : Int) = (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503 : Int) * 50454773346178235228739040124351548157414248225780442799593145178450535398903401899909377811348161005922887802431996110488834612057291385884552063968509521484375 * (5280592767383787909677056 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))) = N3.frac (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503) (50357192744983620956041746346518269779797395349546931932071931434056558379749159550695169047448139402988214330769140148898134417311670676244006332006400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50357192744983620956041746346518269779797395349546931932071931434056558379749159550695169047448139402988214330769140148898134417311670676244006332006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503 : Int) * (25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 : Int) = (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503 : Int) * 1 * 50357192744983620956041746346518269779797395349546931932071931434056558379749159550695169047448139402988214330769140148898134417311670676244006332006400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2)))) = N3.frac (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503) (25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G036082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G036082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G036082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((150083473255 : Int) * 1099511627776 - (1200667786039 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G036082P00LogUp - q11EdgeS003G036082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1200667786039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1200667786039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1200667786039 : Int) = (1 : Int) * 1099511627776 * (1200667786039 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G036082P00LogUp - q11EdgeS003G036082P00LogDown) / q11EdgeS003G036082P00LogDown) = N3.frac (1) (1200667786039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1938751920681869406807607234340953386522199720957556879384769360211177497620342642701764008326753367015046251734611895732578175066499321035394243782246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((64626462448979908908974051721466130080272277636787011554171438465781137830802319281595244369765656475735230684279129678725205456854386568 : Int) * 25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 - (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503 : Int) * 734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875) * (1938751920681869406807607234340953386522199720957556879384769360211177497620342642701764008326753367015046251734611895732578175066499321035394243782246400000000000 : Int) = (170633015094841625281981441059494208905008972546247486915282318673682560311447361737648958996779948784874199858834931198735586011613323743290379642523123252745173 : Int) * 734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 * 25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) = N3.frac (170633015094841625281981441059494208905008972546247486915282318673682560311447361737648958996779948784874199858834931198735586011613323743290379642523123252745173) (1938751920681869406807607234340953386522199720957556879384769360211177497620342642701764008326753367015046251734611895732578175066499321035394243782246400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G036082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1938751920681869406807607234340953386522199720957556879384769360211177497620342642701764008326753367015046251734611895732578175066499321035394243782246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((170633015094841625281981441059494208905008972546247486915282318673682560311447361737648958996779948784874199858834931198735586011613323743290379642523123252745173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1938751920681869406807607234340953386522199720957556879384769360211177497620342642701764008326753367015046251734611895732578175066499321035394243782246400000000000) * (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 : Int) = (27913221390102291273573611019094726208091210983253678015309461380255953029518550911293561038218248316184755965256258684432846095841492321171788026471531923725688971080749 : Int) * 1938751920681869406807607234340953386522199720957556879384769360211177497620342642701764008326753367015046251734611895732578175066499321035394243782246400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) + ((q11EdgeS003G036082P00LogK : Rat) * L2.lo)) = N3.frac (27913221390102291273573611019094726208091210983253678015309461380255953029518550911293561038218248316184755965256258684432846095841492321171788026471531923725688971080749) (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((64626462448979908908974051721466130080272277636787011554171438465781137830802319281595244369765656475735230684279129678725205456854386568 : Int) * 25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 + (116118189021916309682980926270305824962691280942489682443523347285139811023452127387049103274880920520297712340199614516936769492306234827004503 : Int) * 734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875) * (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 : Int) = (34126603018968328632836510086921180016814323634668906233947916763418731322808568729835971321681513278087220838099338264916657280470791870310576291536657322287727 : Int) * 734293290956576793415341125269774467464210810489636709687421549834294950265024866877307284944630712388021445106291937772915189287060546875 * 25178596372491810478020873173259134889898697674773465966035965717028279189874579775347584523724069701494107165384570074449067208655835338122003166003200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) = N3.frac (34126603018968328632836510086921180016814323634668906233947916763418731322808568729835971321681513278087220838099338264916657280470791870310576291536657322287727) (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1200667786039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((34126603018968328632836510086921180016814323634668906233947916763418731322808568729835971321681513278087220838099338264916657280470791870310576291536657322287727 : Int) * 1200667786039 + (1 : Int) * 387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000) * (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 : Int) = (34126603019291274237478374779025519296452597735410497425653787449117651969372811267370049103274067613665306427142920643809783231606857182317700731068177322287727 : Int) * 387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 * 1200667786039 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) + ((q11EdgeS003G036082P00LogUp - q11EdgeS003G036082P00LogDown) / q11EdgeS003G036082P00LogDown)) = N3.frac (34126603019291274237478374779025519296452597735410497425653787449117651969372811267370049103274067613665306427142920643809783231606857182317700731068177322287727) (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G036082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((34126603019291274237478374779025519296452597735410497425653787449117651969372811267370049103274067613665306427142920643809783231606857182317700731068177322287727 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000) * (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 : Int) = (27913221390118060276594001025706026270502043313326792341344920540547171909344588346055510662386520528771238975935293633205731082656826168435101311265972958889402354748371 : Int) * 387750384136373881361521446868190677304439944191511375876953872042235499524068528540352801665350673403009250346922379146515635013299864207078848756449280000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) + ((q11EdgeS003G036082P00LogUp - q11EdgeS003G036082P00LogDown) / q11EdgeS003G036082P00LogDown)) + ((q11EdgeS003G036082P00LogK : Rat) * L2.hi)) = N3.frac (27913221390118060276594001025706026270502043313326792341344920540547171909344588346055510662386520528771238975935293633205731082656826168435101311265972958889402354748371) (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1621016749360 : Int) * 18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 ≤ (27913221390102291273573611019094726208091210983253678015309461380255953029518550911293561038218248316184755965256258684432846095841492321171788026471531923725688971080749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1859698048547532493248680375299990629836937176066467855887358053783399422480417242418560286167067502828479459573738621258195092735457882573738819020955100084922927284224 rfl
  have hInt114 : (27913221390102291273573611019094726208091210983253678015309461380255953029518550911293561038218248316184755965256258684432846095841492321171788026471531923725688971080749 : Int) * 1099511627776 < ((1621016749360 : Int)+1) * 18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17073426176861348432606859022560882285418919473909673544354530229528880827718241377715853857648883346927831592522080673005263648148324549412533092915044899915077072715775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) + ((q11EdgeS003G036082P00LogK : Rat) * L2.lo))) = N3.frac (1621016749360) 1099511627776 := root129_rdn_cert (1621016749360 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1621016749362 : Int)-1) * 18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 < (27913221390118060276594001025706026270502043313326792341344920540547171909344588346055510662386520528771238975935293633205731082656826168435101311265972958889402354748371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264776002492328254947074314343763808277930239083204483013642527100866775304396958852556736784166899747076009545464911954753073205828101968799035989912225188801094352895 rfl
  have hInt118 : (27913221390118060276594001025706026270502043313326792341344920540547171909344588346055510662386520528771238975935293633205731082656826168435101311265972958889402354748371 : Int) * 1099511627776 ≤ (1621016749362 : Int) * 18933124225408880925855539397860872915255856649976141400241888283312280250198658620134414143815950849756311052095819294263458740883782431986271911936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668348222916552670908465083517109106977926410892936917228245756211413474894261661281857407031783950009235042550354382308705667677954330017472875946087774811198905647104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) + ((q11EdgeS003G036082P00LogUp - q11EdgeS003G036082P00LogDown) / q11EdgeS003G036082P00LogDown)) + ((q11EdgeS003G036082P00LogK : Rat) * L2.hi))) = N3.frac (1621016749362) 1099511627776 := root129_rup_cert (1621016749362 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G036082P00LogPositive.lo = N3.frac (101313546835) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G036082P00LogPositive.hi = N3.frac (810508374681) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1621016749360 : Int) * 68719476736 = (101313546835 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) + ((q11EdgeS003G036082P00LogK : Rat) * L2.lo))) = q11EdgeS003G036082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1621016749362 : Int) * 549755813888 = (810508374681 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P00LogY * q11EdgeS003G036082P00LogP6) / ((1 : Rat) - (q11EdgeS003G036082P00LogY ^ 2))))) + ((q11EdgeS003G036082P00LogUp - q11EdgeS003G036082P00LogDown) / q11EdgeS003G036082P00LogDown)) + ((q11EdgeS003G036082P00LogK : Rat) * L2.hi))) = q11EdgeS003G036082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G036082P00LogValue : QI := ⟨((101313546835 : Rat) / 68719476736), ((810508374681 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082P00LogValue_exact : logI q11EdgeS003G036082P00LogArgument = q11EdgeS003G036082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P00LogArgument q11EdgeS003G036082P00LogK q11EdgeS003G036082P00LogPositive q11EdgeS003G036082P00LogValue q11EdgeS003G036082P00LogK_exact q11EdgeS003G036082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P00LogArgument = N3.frac (29498468173469577013937409396581689735201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (29498468173469577013937409396581689735201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29498468173469577013937409396581689735200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P00LogPositive.lo = N3.frac (101313546835) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G036082P00LogPositive.hi = N3.frac (810508374681) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G036082P00LogValue.lo = N3.frac (101313546835) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G036082P00LogValue.hi = N3.frac (810508374681) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (101313546835 : Int) * 68719476736 = (101313546835 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G036082P00LogPositive.lo = q11EdgeS003G036082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810508374681 : Int) * 549755813888 = (810508374681 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G036082P00LogPositive.hi = q11EdgeS003G036082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P00AtanMagnitude : Rat := ((166846538506032012399 : Rat) / 40751696431250000000)
def q11EdgeS003G036082P00AtanReduced : Rat := ((40751696431250000000 : Rat) / 166846538506032012399)
def q11EdgeS003G036082P00AtanRatio : Rat := ((-3839752781032012399 : Rat) / 708137850455378049596)
def q11EdgeS003G036082P00AtanDown : Rat := ((-5961908163 : Rat) / 1099511627776)
def q11EdgeS003G036082P00AtanUp : Rat := ((-2980954081 : Rat) / 549755813888)
def q11EdgeS003G036082P00AtanIndex : Nat := 1
theorem q11EdgeS003G036082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P00AtanArgument = q11EdgeS003G036082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P00AtanArgument = N3.frac (166846538506032012399) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (166846538506032012399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166846538506032012399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P00AtanMagnitude = N3.frac (166846538506032012399) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (166846538506032012399 : Int) * 40751696431250000000 = (166846538506032012399 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082P00AtanArgument = q11EdgeS003G036082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P00AtanMagnitude = q11EdgeS003G036082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P00AtanMagnitude = N3.frac (166846538506032012399) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (166846538506032012399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126094842074782012398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (166846538506032012399 : Int) = (40751696431250000000 : Int) * 1 * (166846538506032012399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P00AtanMagnitude) = N3.frac (40751696431250000000) (166846538506032012399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P00AtanReduced = N3.frac (40751696431250000000) (166846538506032012399) := rfl
  have hInt14 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 166846538506032012399 = (40751696431250000000 : Int) * 166846538506032012399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P00AtanMagnitude) = q11EdgeS003G036082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P00AtanIndex_exact : atIdx q11EdgeS003G036082P00AtanReduced = q11EdgeS003G036082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P00AtanReduced = N3.frac (40751696431250000000) (166846538506032012399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (166846538506032012399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166846538506032012398 rfl
  have hInt12 : (1 : Int) * 166846538506032012399 ≤ (40751696431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159167032943967987601 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (166846538506032012399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166846538506032012398 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40751696431250000000 : Int) * 8 < (3 : Int) * 166846538506032012399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174526044068096037196 rfl
  have hBridge25 : q11EdgeS003G036082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082P00AtanIndex]
theorem q11EdgeS003G036082P00AtanRatio_exact : (q11EdgeS003G036082P00AtanReduced - (q11EdgeS003G036082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P00AtanReduced * ((q11EdgeS003G036082P00AtanIndex : Rat) / 4)) = q11EdgeS003G036082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P00AtanReduced = N3.frac (40751696431250000000) (166846538506032012399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (667386154024128049596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 4 - (1 : Int) * 166846538506032012399) * (667386154024128049596 : Int) = (-3839752781032012399 : Int) * 166846538506032012399 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082P00AtanReduced - ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3839752781032012399) (667386154024128049596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (1 : Int) * (166846538506032012399 : Int) = (10187924107812500000 : Int) * 166846538506032012399 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082P00AtanReduced * ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (10187924107812500000) (166846538506032012399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 166846538506032012399 + (10187924107812500000 : Int) * 1) * (166846538506032012399 : Int) = (177034462613844512399 : Int) * 1 * 166846538506032012399 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P00AtanReduced * ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (177034462613844512399) (166846538506032012399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (667386154024128049596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (166846538506032012399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (708137850455378049596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177034462613844512399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3839752781032012399 : Int) * 166846538506032012399 * (708137850455378049596 : Int) = (-3839752781032012399 : Int) * 667386154024128049596 * (177034462613844512399 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P00AtanReduced - ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P00AtanReduced * ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3839752781032012399) (708137850455378049596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P00AtanRatio = N3.frac (-3839752781032012399) (708137850455378049596) := rfl
  have hInt35 : (708137850455378049596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (708137850455378049596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3839752781032012399 : Int) * 708137850455378049596 = (-3839752781032012399 : Int) * 708137850455378049596 := rfl
  have hBridge38 : ((q11EdgeS003G036082P00AtanReduced - ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P00AtanReduced * ((q11EdgeS003G036082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P00AtanDown_exact : rdn q11EdgeS003G036082P00AtanRatio = q11EdgeS003G036082P00AtanDown := by
  have hBridge1 : q11EdgeS003G036082P00AtanRatio = N3.frac (-3839752781032012399) (708137850455378049596) := rfl
  have hInt2 : 0 < (708137850455378049596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-5961908163 : Int) * 708137850455378049596 ≤ (-3839752781032012399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629260811147906457524 rfl
  have hInt4 : (-3839752781032012399 : Int) * 1099511627776 < ((-5961908163 : Int)+1) * 708137850455378049596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78877039307471592071 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P00AtanRatio) = N3.frac (-5961908163) 1099511627776 := root129_rdn_cert (-5961908163 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5961908163 : Int) * 1099511627776 = (-5961908163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P00AtanRatio) = q11EdgeS003G036082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P00AtanUp_exact : rup q11EdgeS003G036082P00AtanRatio = q11EdgeS003G036082P00AtanUp := by
  have hBridge1 : q11EdgeS003G036082P00AtanRatio = N3.frac (-3839752781032012399) (708137850455378049596) := rfl
  have hInt2 : 0 < (708137850455378049596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-5961908162 : Int)-1) * 708137850455378049596 < (-3839752781032012399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629260811147906457523 rfl
  have hInt4 : (-3839752781032012399 : Int) * 1099511627776 ≤ (-5961908162 : Int) * 708137850455378049596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78877039307471592072 rfl
  have hBridge5 : (rup q11EdgeS003G036082P00AtanRatio) = N3.frac (-5961908162) 1099511627776 := root129_rup_cert (-5961908162 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P00AtanUp = N3.frac (-2980954081) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5961908162 : Int) * 549755813888 = (-2980954081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P00AtanRatio) = q11EdgeS003G036082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P00AtanH0 : Rat := ((994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G036082P00AtanH1 : Rat := ((822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G036082P00AtanH2 : Rat := ((136044366906441116095434792334725874171150916574299902524372509893178073557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G036082P00AtanH3 : Rat := ((16076150383144754138698206961562952376414996587831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G036082P00AtanH4 : Rat := ((13297864116620424507456815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P00AtanP1 : Rat := ((35544348944046034569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082P00AtanP2 : Rat := ((1263400741856106452704047409453543015761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082P00AtanP3 : Rat := ((44906756824700074100748319603304327016372836084637517842009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082P00AtanP4 : Rat := ((1596181434522560135175268159966980666365454852665304431382857693643582694409121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082P00AtanP5 : Rat := ((56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082P00AtanP6 : Rat := ((2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082P00AtanH6_exact : hsum (-q11EdgeS003G036082P00AtanDown ^ 2) 6 0 = q11EdgeS003G036082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge8 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (-35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P00AtanH5_exact : hsum (-q11EdgeS003G036082P00AtanDown ^ 2) 5 1 = q11EdgeS003G036082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge8 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (-35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-35544348944046034569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH6)) = q11EdgeS003G036082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P00AtanDown ^ 2) 5 0 q11EdgeS003G036082P00AtanH6 q11EdgeS003G036082P00AtanH5 q11EdgeS003G036082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_543a8428da668388 : q11EdgeS003G036082P00AtanH4 = N3.frac (13297864116620424507456815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanH4_exact : hsum (-q11EdgeS003G036082P00AtanDown ^ 2) 4 2 = q11EdgeS003G036082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge8 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (-35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P00AtanH4 = N3.frac (13297864116620424507456815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_543a8428da668388
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35544348944046034569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-35544348944046034569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH5) = N3.frac (-35544348944046034569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-35544348944046034569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297864116620424507456815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH5)) = N3.frac (13297864116620424507456815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297864116620424507456815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297864116620424507456815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH5)) = q11EdgeS003G036082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P00AtanDown ^ 2) 4 1 q11EdgeS003G036082P00AtanH5 q11EdgeS003G036082P00AtanH4 q11EdgeS003G036082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73d076108c53ad64 : q11EdgeS003G036082P00AtanH3 = N3.frac (16076150383144754138698206961562952376414996587831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanH3_exact : hsum (-q11EdgeS003G036082P00AtanDown ^ 2) 3 3 = q11EdgeS003G036082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge8 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (-35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P00AtanH3 = N3.frac (16076150383144754138698206961562952376414996587831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73d076108c53ad64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P00AtanH4 = N3.frac (13297864116620424507456815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_543a8428da668388
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35544348944046034569 : Int) * (13297864116620424507456815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-52518213596851648903742616594405685751626415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH4) = N3.frac (-52518213596851648903742616594405685751626415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-52518213596851648903742616594405685751626415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076150383144754138698206961562952376414996587831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH4)) = N3.frac (16076150383144754138698206961562952376414996587831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076150383144754138698206961562952376414996587831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076150383144754138698206961562952376414996587831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH4)) = q11EdgeS003G036082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P00AtanDown ^ 2) 3 2 q11EdgeS003G036082P00AtanH4 q11EdgeS003G036082P00AtanH3 q11EdgeS003G036082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e2cf0b5d98274a3 : q11EdgeS003G036082P00AtanH2 = N3.frac (136044366906441116095434792334725874171150916574299902524372509893178073557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanH2_exact : hsum (-q11EdgeS003G036082P00AtanDown ^ 2) 2 4 = q11EdgeS003G036082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge8 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (-35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P00AtanH2 = N3.frac (136044366906441116095434792334725874171150916574299902524372509893178073557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e2cf0b5d98274a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P00AtanH3 = N3.frac (16076150383144754138698206961562952376414996587831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73d076108c53ad64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-35544348944046034569 : Int) * (16076150383144754138698206961562952376414996587831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-571416298895456495823044495770309513068697024551450198233521270729839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH3) = N3.frac (-571416298895456495823044495770309513068697024551450198233521270729839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-571416298895456495823044495770309513068697024551450198233521270729839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136044366906441116095434792334725874171150916574299902524372509893178073557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH3)) = N3.frac (136044366906441116095434792334725874171150916574299902524372509893178073557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136044366906441116095434792334725874171150916574299902524372509893178073557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136044366906441116095434792334725874171150916574299902524372509893178073557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH3)) = q11EdgeS003G036082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P00AtanDown ^ 2) 2 3 q11EdgeS003G036082P00AtanH3 q11EdgeS003G036082P00AtanH2 q11EdgeS003G036082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8b7cd25eeed167f4 : q11EdgeS003G036082P00AtanH1 = N3.frac (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanH1_exact : hsum (-q11EdgeS003G036082P00AtanDown ^ 2) 1 5 = q11EdgeS003G036082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge8 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (-35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P00AtanH1 = N3.frac (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b7cd25eeed167f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P00AtanH2 = N3.frac (136044366906441116095434792334725874171150916574299902524372509893178073557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e2cf0b5d98274a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-35544348944046034569 : Int) * (136044366906441116095434792334725874171150916574299902524372509893178073557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-4835608449194371575480364944247005223657558566152966002509935808773665112128087962464446791933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH2) = N3.frac (-4835608449194371575480364944247005223657558566152966002509935808773665112128087962464446791933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-4835608449194371575480364944247005223657558566152966002509935808773665112128087962464446791933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH2)) = N3.frac (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH2)) = q11EdgeS003G036082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P00AtanDown ^ 2) 1 4 q11EdgeS003G036082P00AtanH2 q11EdgeS003G036082P00AtanH1 q11EdgeS003G036082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_24935c54139b7c4e : q11EdgeS003G036082P00AtanH0 = N3.frac (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanH0_exact : hsum (-q11EdgeS003G036082P00AtanDown ^ 2) 0 6 = q11EdgeS003G036082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge8 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (-35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P00AtanH0 = N3.frac (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24935c54139b7c4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P00AtanH1 = N3.frac (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b7cd25eeed167f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-35544348944046034569 : Int) * (822340502004202798607356915780444823106370268431612857531603489204128273430210227494953010130205961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-9743185918019790572940752857358078119959433642153392668427312177330265988881348118482102223451109887956483949765288603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH1) = N3.frac (-9743185918019790572940752857358078119959433642153392668427312177330265988881348118482102223451109887956483949765288603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-9743185918019790572940752857358078119959433642153392668427312177330265988881348118482102223451109887956483949765288603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH1)) = N3.frac (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P00AtanDown ^ 2)) * q11EdgeS003G036082P00AtanH1)) = q11EdgeS003G036082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P00AtanDown ^ 2) 0 5 q11EdgeS003G036082P00AtanH1 q11EdgeS003G036082P00AtanH0 q11EdgeS003G036082P00AtanH1_exact hBridge33
theorem q11EdgeS003G036082P00AtanP0_exact : (q11EdgeS003G036082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_073345a84b1b9520 : q11EdgeS003G036082P00AtanP1 = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanP1_exact : (q11EdgeS003G036082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P00AtanP1 = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_073345a84b1b9520
  have hBridge2 : q11EdgeS003G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge10 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35544348944046034569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00AtanP0 * (q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35544348944046034569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (35544348944046034569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P00AtanP0 * (q11EdgeS003G036082P00AtanDown ^ 2)) = q11EdgeS003G036082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00AtanDown ^ 2) 0 q11EdgeS003G036082P00AtanP0 q11EdgeS003G036082P00AtanP1 q11EdgeS003G036082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b548affc099e890 : q11EdgeS003G036082P00AtanP2 = N3.frac (1263400741856106452704047409453543015761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanP2_exact : (q11EdgeS003G036082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P00AtanP2 = N3.frac (1263400741856106452704047409453543015761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b548affc099e890
  have hBridge2 : q11EdgeS003G036082P00AtanP1 = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_073345a84b1b9520
  have hBridge3 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge10 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35544348944046034569 : Int) * (35544348944046034569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1263400741856106452704047409453543015761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00AtanP1 * (q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (1263400741856106452704047409453543015761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1263400741856106452704047409453543015761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1263400741856106452704047409453543015761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P00AtanP1 * (q11EdgeS003G036082P00AtanDown ^ 2)) = q11EdgeS003G036082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00AtanDown ^ 2) 1 q11EdgeS003G036082P00AtanP1 q11EdgeS003G036082P00AtanP2 q11EdgeS003G036082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e1747b5b6ac2900 : q11EdgeS003G036082P00AtanP3 = N3.frac (44906756824700074100748319603304327016372836084637517842009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanP3_exact : (q11EdgeS003G036082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P00AtanP3 = N3.frac (44906756824700074100748319603304327016372836084637517842009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e1747b5b6ac2900
  have hBridge2 : q11EdgeS003G036082P00AtanP2 = N3.frac (1263400741856106452704047409453543015761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b548affc099e890
  have hBridge3 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge10 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1263400741856106452704047409453543015761 : Int) * (35544348944046034569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (44906756824700074100748319603304327016372836084637517842009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00AtanP2 * (q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (44906756824700074100748319603304327016372836084637517842009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44906756824700074100748319603304327016372836084637517842009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (44906756824700074100748319603304327016372836084637517842009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P00AtanP2 * (q11EdgeS003G036082P00AtanDown ^ 2)) = q11EdgeS003G036082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00AtanDown ^ 2) 2 q11EdgeS003G036082P00AtanP2 q11EdgeS003G036082P00AtanP3 q11EdgeS003G036082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5efabb47cf7affd9 : q11EdgeS003G036082P00AtanP4 = N3.frac (1596181434522560135175268159966980666365454852665304431382857693643582694409121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanP4_exact : (q11EdgeS003G036082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P00AtanP4 = N3.frac (1596181434522560135175268159966980666365454852665304431382857693643582694409121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5efabb47cf7affd9
  have hBridge2 : q11EdgeS003G036082P00AtanP3 = N3.frac (44906756824700074100748319603304327016372836084637517842009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e1747b5b6ac2900
  have hBridge3 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge10 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44906756824700074100748319603304327016372836084637517842009 : Int) * (35544348944046034569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1596181434522560135175268159966980666365454852665304431382857693643582694409121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00AtanP3 * (q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (1596181434522560135175268159966980666365454852665304431382857693643582694409121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1596181434522560135175268159966980666365454852665304431382857693643582694409121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1596181434522560135175268159966980666365454852665304431382857693643582694409121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P00AtanP3 * (q11EdgeS003G036082P00AtanDown ^ 2)) = q11EdgeS003G036082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00AtanDown ^ 2) 3 q11EdgeS003G036082P00AtanP3 q11EdgeS003G036082P00AtanP4 q11EdgeS003G036082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d378f3c6e6daacab : q11EdgeS003G036082P00AtanP5 = N3.frac (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanP5_exact : (q11EdgeS003G036082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P00AtanP5 = N3.frac (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d378f3c6e6daacab
  have hBridge2 : q11EdgeS003G036082P00AtanP4 = N3.frac (1596181434522560135175268159966980666365454852665304431382857693643582694409121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5efabb47cf7affd9
  have hBridge3 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge10 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1596181434522560135175268159966980666365454852665304431382857693643582694409121 : Int) * (35544348944046034569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00AtanP4 * (q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P00AtanP4 * (q11EdgeS003G036082P00AtanDown ^ 2)) = q11EdgeS003G036082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00AtanDown ^ 2) 4 q11EdgeS003G036082P00AtanP4 q11EdgeS003G036082P00AtanP5 q11EdgeS003G036082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da793b142d4aa17d : q11EdgeS003G036082P00AtanP6 = N3.frac (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanP6_exact : (q11EdgeS003G036082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P00AtanP6 = N3.frac (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da793b142d4aa17d
  have hBridge2 : q11EdgeS003G036082P00AtanP5 = N3.frac (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d378f3c6e6daacab
  have hBridge3 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5961908163 : Int) * (-5961908163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (35544348944046034569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P00AtanDown ^ 2) = (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanDown) := pow_two q11EdgeS003G036082P00AtanDown
  have hBridge10 : (q11EdgeS003G036082P00AtanDown ^ 2) = N3.frac (35544348944046034569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56735229886677845009277587853238547532598874519621155661693204113515053984312731089271206594903849 : Int) * (35544348944046034569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P00AtanP5 * (q11EdgeS003G036082P00AtanDown ^ 2)) = N3.frac (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P00AtanP5 * (q11EdgeS003G036082P00AtanDown ^ 2)) = q11EdgeS003G036082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P00AtanDown ^ 2) 5 q11EdgeS003G036082P00AtanP5 q11EdgeS003G036082P00AtanP6 q11EdgeS003G036082P00AtanP5_exact hBridge19
def q11EdgeS003G036082P00AtanSeries : QI := ⟨((-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363 : Rat) / (5005 * 2 ^ 520)), ((-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G036082P00AtanShifted : QI := ⟨((392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461 : Rat) / (477313995361328125 * 2 ^ 520)), ((392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082P00AtanPositive : QI := ⟨((2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082P00AtanValue : QI := ⟨((731856893623 : Rat) / 549755813888), ((91482111703 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_1aadcd91b9c16988 : q11EdgeS003G036082P00AtanSeries.lo = N3.frac (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76ed244b63a76401 : q11EdgeS003G036082P00AtanSeries.hi = N3.frac (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanSeries_exact : atser q11EdgeS003G036082P00AtanRatio = q11EdgeS003G036082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P00AtanRatio q11EdgeS003G036082P00AtanDown q11EdgeS003G036082P00AtanUp q11EdgeS003G036082P00AtanH0 q11EdgeS003G036082P00AtanP6 q11EdgeS003G036082P00AtanSeries
    q11EdgeS003G036082P00AtanDown_exact q11EdgeS003G036082P00AtanUp_exact q11EdgeS003G036082P00AtanH0_exact q11EdgeS003G036082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P00AtanDown = N3.frac (-5961908163) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P00AtanUp = N3.frac (-2980954081) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082P00AtanH0 = N3.frac (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24935c54139b7c4e
  have hBridge7 : q11EdgeS003G036082P00AtanP6 = N3.frac (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da793b142d4aa17d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5961908163 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5961908162 rfl
  have hBridge11 : q11EdgeS003G036082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-5961908163 : Int) * (994156459877541787226955940468302213538816770805608899047135424955972004210494978584294978910629613992934764725558019661157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-5927069513443098361641997755119313009648040823227259781414559611811483407502020383092218418367195543134016798143788812147966412324591 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanH0) = N3.frac (-5927069513443098361641997755119313009648040823227259781414559611811483407502020383092218418367195543134016798143788812147966412324591) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G036082P00AtanDown) = N3.frac (5961908163) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5961908163) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5961908163 : Int) * (2016616808512746681778660633450977688728608082896933934162160302828363221677003908443872551198083961504391812285156081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12022884212315152331647360189778134742761961621051011109753088075146970679245108151134428390319492200052411306013235723042989203 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G036082P00AtanDown) * q11EdgeS003G036082P00AtanP6) = N3.frac (12022884212315152331647360189778134742761961621051011109753088075146970679245108151134428390319492200052411306013235723042989203) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12022884212315152331647360189778134742761961621051011109753088075146970679245108151134428390319492200052411306013235723042989203 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12022884212315152331647360189778134742761961621051011109753088075146970679245108151134428390319492200052411306013235723042989203 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G036082P00AtanDown) * q11EdgeS003G036082P00AtanP6) / (13 : Rat)) = N3.frac (12022884212315152331647360189778134742761961621051011109753088075146970679245108151134428390319492200052411306013235723042989203) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-5927069513443098361641997755119313009648040823227259781414559611811483407502020383092218418367195543134016798143788812147966412324591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12022884212315152331647360189778134742761961621051011109753088075146970679245108151134428390319492200052411306013235723042989203 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanH0) - (((-q11EdgeS003G036082P00AtanDown) * q11EdgeS003G036082P00AtanP6) / (13 : Rat))) = N3.frac (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-5927069513443098361641997755119313009648040823227259781414559611811483407502020383092218418367195543134016798143788812147966412324591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12022884212315152331647360189778134742761961621051011109753088075146970679245108151134428390319492200052411306013235723042989203 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-93150035802877027522850614042765870879444712286591956129171717479601001731507729893620319718611867718473268829101425818659060542361935547804999746926786019053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanH0) + (((-q11EdgeS003G036082P00AtanDown) * q11EdgeS003G036082P00AtanP6) / (13 : Rat))) = N3.frac (-93150035802877027522850614042765870879444712286591956129171717479601001731507729893620319718611867718473268829101425818659060542361935547804999746926786019053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2980954081 : Int) * 1099511627776 - (-5961908163 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G036082P00AtanUp - q11EdgeS003G036082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-93150035802877027522850614042765870879444712286591956129171717479601001731507729893620319718611867718473268829101425818659060542361935547804999746926786019053 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanH0) + (((-q11EdgeS003G036082P00AtanDown) * q11EdgeS003G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P00AtanUp - q11EdgeS003G036082P00AtanDown)) = N3.frac (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G036082P00AtanSeries.lo = N3.frac (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1aadcd91b9c16988
  have hBridge53 : q11EdgeS003G036082P00AtanSeries.hi = N3.frac (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76ed244b63a76401
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanH0) - (((-q11EdgeS003G036082P00AtanDown) * q11EdgeS003G036082P00AtanP6) / (13 : Rat))) = q11EdgeS003G036082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G036082P00AtanDown * q11EdgeS003G036082P00AtanH0) + (((-q11EdgeS003G036082P00AtanDown) * q11EdgeS003G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P00AtanUp - q11EdgeS003G036082P00AtanDown)) = q11EdgeS003G036082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cccbbaf7e2afd9f5 : q11EdgeS003G036082P00AtanShifted.lo = N3.frac (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd74831d8be9ec1d : q11EdgeS003G036082P00AtanShifted.hi = N3.frac (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanShifted_exact : atanS q11EdgeS003G036082P00AtanReduced = q11EdgeS003G036082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P00AtanReduced q11EdgeS003G036082P00AtanRatio q11EdgeS003G036082P00AtanIndex q11EdgeS003G036082P00AtanSeries q11EdgeS003G036082P00AtanShifted
    q11EdgeS003G036082P00AtanIndex_exact q11EdgeS003G036082P00AtanRatio_exact q11EdgeS003G036082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P00AtanSeries.lo = N3.frac (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1aadcd91b9c16988
  have hBridge9 : q11EdgeS003G036082P00AtanSeries.hi = N3.frac (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76ed244b63a76401
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-93150035802877027522850614052023491722927379581960423475300881231527712179717008448130197536475035141492002105474935679205069536402292253435191253669887705363 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082P00AtanSeries.lo) = N3.frac (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-93150035787252676028519072924700976744329914926320222425133536869550921148582744340827392789909735672640491513446492028396420394770218429530161878968803688173 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082P00AtanSeries.hi) = N3.frac (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P00AtanShifted.lo = N3.frac (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cccbbaf7e2afd9f5
  have hBridge21 : q11EdgeS003G036082P00AtanShifted.hi = N3.frac (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd74831d8be9ec1d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082P00AtanSeries.lo) = q11EdgeS003G036082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082P00AtanSeries.hi) = q11EdgeS003G036082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8f65a53a56f7939b : q11EdgeS003G036082P00AtanPositive.lo = N3.frac (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d3b52aaf44e2c30 : q11EdgeS003G036082P00AtanPositive.hi = N3.frac (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P00AtanPositive_exact : atanP q11EdgeS003G036082P00AtanMagnitude = q11EdgeS003G036082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P00AtanMagnitude q11EdgeS003G036082P00AtanReduced q11EdgeS003G036082P00AtanShifted q11EdgeS003G036082P00AtanPositive
    q11EdgeS003G036082P00AtanReduced_exact q11EdgeS003G036082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P00AtanMagnitude = N3.frac (166846538506032012399) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (166846538506032012399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126094842074782012398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P00AtanShifted.lo = N3.frac (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cccbbaf7e2afd9f5
  have hBridge24 : q11EdgeS003G036082P00AtanShifted.hi = N3.frac (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd74831d8be9ec1d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (392472903264459627530544477199700519046682510793508194929642097090907451306457097964496695591257564687642250531099696785742950001570714756908861755097982517736860262643111587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P00AtanShifted.hi) = N3.frac (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (392472903262969573254203052885556745338140461561498061748775772853160827828029825766723100889541087483345669110817426001510808775741930241682418948411613020488026319123802461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P00AtanShifted.lo) = N3.frac (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P00AtanPositive.lo = N3.frac (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f65a53a56f7939b
  have hBridge46 : q11EdgeS003G036082P00AtanPositive.hi = N3.frac (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d3b52aaf44e2c30
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P00AtanShifted.hi) = q11EdgeS003G036082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P00AtanShifted.lo) = q11EdgeS003G036082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P00AtanValue_exact : atanI q11EdgeS003G036082P00AtanArgument = q11EdgeS003G036082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P00AtanArgument q11EdgeS003G036082P00AtanMagnitude q11EdgeS003G036082P00AtanPositive q11EdgeS003G036082P00AtanValue
    q11EdgeS003G036082P00AtanMagnitude_exact q11EdgeS003G036082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P00AtanArgument = N3.frac (166846538506032012399) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (166846538506032012399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166846538506032012399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P00AtanPositive.lo = N3.frac (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f65a53a56f7939b
  have hBridge10 : q11EdgeS003G036082P00AtanPositive.hi = N3.frac (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d3b52aaf44e2c30
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1463713787246 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1589206324817133857985929316246771635534093409705460095982902991361728914012126799411342165754019267221586526327084628482619459039552457247916557534736977430328577462766665728 rfl
  have hInt13 : (2181012983231151142466452037007565976167698912976705867057889272539383343602954196769792854153174363255321841246439535926504740605066184732769335131414789053761464152039778653 : Int) * 1099511627776 < ((1463713787246 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49125674434885147955672127015441740150335934339093831153484338370386051088412815307734515455095763432432259078759187057493777861663181975274370523745710569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P00AtanPositive.lo) = N3.frac (1463713787246) 1099511627776 := root129_rdn_cert (1463713787246 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1463713787248 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1589206337426689442302332041345717099067191965338920580193545164110675879885960134791757233060155628634234768300072149499737931187168954285721440085509499779257458715938258943 rfl
  have hInt17 : (2181012983232641196750985121317969844905948969425027067117177743497352736717063405616227023680393538533213806072767381864006975757924188325696344122607236747126252735851501219 : Int) * 1099511627776 ≤ (1463713787248 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49125661825329563639269401916496276617237378705633346942842165621439085214579479927319448148959402019784017105771666040375305714046684937469487972973188220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G036082P00AtanPositive.hi) = N3.frac (1463713787248) 1099511627776 := root129_rup_cert (1463713787248 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P00AtanValue.lo = N3.frac (731856893623) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G036082P00AtanValue.hi = N3.frac (91482111703) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463713787246 : Int) * 549755813888 = (731856893623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P00AtanPositive.lo) = q11EdgeS003G036082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1463713787248 : Int) * 68719476736 = (91482111703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P00AtanPositive.hi) = q11EdgeS003G036082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P00 : EV := ⟨⟨((4346341823 : Rat) / 34359738368), ((34770734585 : Rat) / 274877906944)⟩, ⟨((101313546835 : Rat) / 137438953472), ((810508374681 : Rat) / 1099511627776)⟩, ⟨((731856893623 : Rat) / 549755813888), ((91482111703 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G036082P00AtU_exact : edge q11EdgeS003G036082P00U q11EdgeS003G036082Y = q11EdgeS003G036082P00 := by
  refine q11Edge082_exact q11EdgeS003G036082P00U q11EdgeS003G036082Y q11EdgeS003G036082P00LogArgument q11EdgeS003G036082P00AtanArgument q11EdgeS003G036082P00LogValue q11EdgeS003G036082P00AtanValue q11EdgeS003G036082P00
    q11EdgeS003G036082P00LogArgument_exact q11EdgeS003G036082P00AtanArgument_exact q11EdgeS003G036082P00LogValue_exact q11EdgeS003G036082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P00U = N3.frac (166846538506032012399) (82178501983928005000) := rfl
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
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (166846538506032012399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166846538506032012399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P00LogValue.lo = N3.frac (101313546835) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G036082P00LogValue.hi = N3.frac (810508374681) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (101313546835 : Int) * (137438953472 : Int) = (101313546835 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.lo) = N3.frac (101313546835) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (810508374681 : Int) * (1099511627776 : Int) = (810508374681 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.hi) = N3.frac (810508374681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P00AtanValue.lo = N3.frac (731856893623) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G036082P00AtanValue.hi = N3.frac (91482111703) (68719476736) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((101313546835 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-36125406637 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.lo) - (1 : Rat)) = N3.frac (-36125406637) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (166846538506032012399 : Int) * (-36125406637 : Int) * (11294527310567740770992783360000 : Int) = (-6027399049506284925253300892163 : Int) * 82178501983928005000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.lo) - (1 : Rat))) = N3.frac (-6027399049506284925253300892163) (11294527310567740770992783360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (731856893623 : Int) * (564726365528387038549639168 : Int) = (372805124500526499786484375 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.lo) = N3.frac (372805124500526499786484375) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11294527310567740770992783360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6027399049506284925253300892163 : Int) * 564726365528387038549639168 + (372805124500526499786484375 : Int) * 11294527310567740770992783360000) * (11294527310567740770992783360000 : Int) = (1428703440504245070476386607837 : Int) * 11294527310567740770992783360000 * 564726365528387038549639168 := rfl
  have hBridge57 : ((q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.lo)) = N3.frac (1428703440504245070476386607837) (11294527310567740770992783360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((810508374681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-289003253095 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.hi) - (1 : Rat)) = N3.frac (-289003253095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (166846538506032012399 : Int) * (-289003253095 : Int) * (18071243696908385233588453376000 : Int) = (-9643838479176686572704075024981 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.hi) - (1 : Rat))) = N3.frac (-9643838479176686572704075024981) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (70590795691048379818704896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (91482111703 : Int) * (70590795691048379818704896 : Int) = (46600640562629486998984375 : Int) * 16435700396785601 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.hi) = N3.frac (46600640562629486998984375) (70590795691048379818704896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70590795691048379818704896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9643838479176686572704075024981 : Int) * 70590795691048379818704896 + (46600640562629486998984375 : Int) * 18071243696908385233588453376000) * (18071243696908385233588453376000 : Int) = (2285925504856462099035924975019 : Int) * 18071243696908385233588453376000 * 70590795691048379818704896 := rfl
  have hBridge77 : ((q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.hi)) = N3.frac (2285925504856462099035924975019) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11294527310567740770992783360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (139082938336 : Int) * 11294527310567740770992783360000 ≤ (1428703440504245070476386607837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8033056874693293393659939520512 rfl
  have hInt80 : (1428703440504245070476386607837 : Int) * 1099511627776 < ((139082938336 : Int)+1) * 11294527310567740770992783360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3261470435874447377332843839487 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.lo))) = N3.frac (139082938336) 1099511627776 := root129_rdn_cert (139082938336 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18071243696908385233588453376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((139082938340 : Int)-1) * 18071243696908385233588453376000 < (2285925504856462099035924975019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13251887368198616988368444063743 rfl
  have hInt84 : (2285925504856462099035924975019 : Int) * 1099511627776 ≤ (139082938340 : Int) * 18071243696908385233588453376000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4819356328709768245220009312256 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.hi))) = N3.frac (139082938340) 1099511627776 := root129_rup_cert (139082938340 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P00.g.lo = N3.frac (4346341823) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (139082938336 : Int) * 34359738368 = (4346341823 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.lo))) = q11EdgeS003G036082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P00.g.hi = N3.frac (34770734585) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (139082938340 : Int) * 274877906944 = (34770734585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P00AtanValue.hi))) = q11EdgeS003G036082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P00.l.lo = N3.frac (101313546835) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (101313546835 : Int) * 137438953472 = (101313546835 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.lo) = q11EdgeS003G036082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P00.l.hi = N3.frac (810508374681) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (810508374681 : Int) * 1099511627776 = (810508374681 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P00LogValue.hi) = q11EdgeS003G036082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P00.a.lo = N3.frac (731856893623) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (731856893623 : Int) * 549755813888 = (731856893623 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G036082P00AtanValue.lo = q11EdgeS003G036082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P00.a.hi = N3.frac (91482111703) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (91482111703 : Int) * 68719476736 = (91482111703 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G036082P00AtanValue.hi = q11EdgeS003G036082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P00_exact : edge (q11EdgeS003G036082X - pinnedEdge 0) q11EdgeS003G036082Y = q11EdgeS003G036082P00 := by
  rw [q11EdgeS003G036082P00U_exact]
  exact q11EdgeS003G036082P00AtU_exact

end Li2Lean.P0.Q11Data
end
