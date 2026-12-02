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
def q11EdgeS003G036082E0U : Rat := ((187391164002014013649 : Rat) / 82178501983928005000)
def q11EdgeS003G036082E0LogArgument : Rat := ((36776149108054466709976613622978358295201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082E0AtanArgument : Rat := ((187391164002014013649 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082E0U_exact : q11EdgeS003G036082X = q11EdgeS003G036082E0U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082E0U = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187391164002014013649 : Int) * 82178501983928005000 = (187391164002014013649 : Int) * 82178501983928005000 := rfl
  have hBridge6 : q11EdgeS003G036082X = q11EdgeS003G036082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G036082E0LogArgument_exact : q11EdgeS003G036082E0U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082E0LogArgument := by
  have hBridge1 : q11EdgeS003G036082E0U = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187391164002014013649 : Int) * (187391164002014013649 : Int) * (6753306188322459053755329023280025000000 : Int) = (35115448346029712724000051122978358295201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082E0U * q11EdgeS003G036082E0U) = N3.frac (35115448346029712724000051122978358295201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0U ^ 2) = (q11EdgeS003G036082E0U * q11EdgeS003G036082E0U) := pow_two q11EdgeS003G036082E0U
  have hBridge8 : (q11EdgeS003G036082E0U ^ 2) = N3.frac (35115448346029712724000051122978358295201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35115448346029712724000051122978358295201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (36776149108054466709976613622978358295201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082E0U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (36776149108054466709976613622978358295201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082E0LogArgument = N3.frac (36776149108054466709976613622978358295201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36776149108054466709976613622978358295201 : Int) * 6753306188322459053755329023280025000000 = (36776149108054466709976613622978358295201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082E0U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082E0AtanArgument_exact : q11EdgeS003G036082E0U / q11EdgeS003G036082Y = q11EdgeS003G036082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G036082E0U = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187391164002014013649 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (187391164002014013649 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082E0U / q11EdgeS003G036082Y) = N3.frac (187391164002014013649) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082E0AtanArgument = N3.frac (187391164002014013649) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187391164002014013649 : Int) * 40751696431250000000 = (187391164002014013649 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082E0U / q11EdgeS003G036082Y) = q11EdgeS003G036082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082E0LogK : Int := 3
def q11EdgeS003G036082E0LogDown : Rat := ((748444584799 : Rat) / 1099511627776)
def q11EdgeS003G036082E0LogUp : Rat := ((23388893275 : Rat) / 34359738368)
def q11EdgeS003G036082E0LogY : Rat := ((-351067042977 : Rat) / 1847956212575)
theorem q11EdgeS003G036082E0LogK_exact : logRed q11EdgeS003G036082E0LogArgument = q11EdgeS003G036082E0LogK := by
  have hBridge1 : q11EdgeS003G036082E0LogArgument = N3.frac (36776149108054466709976613622978358295201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2400059502401477115942654229186876744801 : Int) * 36776149108054466709976613622978358295201 + (-13069886610671357667610352749397735271148 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082E0LogArgument.num = (36776149108054466709976613622978358295201 : Int) ∧ q11EdgeS003G036082E0LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (2400059502401477115942654229186876744801) (-13069886610671357667610352749397735271148) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 36776149108054466709976613622978358295201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (36776149108054466709976613622978358295201 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 36776149108054466709976613622978358295201 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (36776149108054466709976613622978358295201 : Int) * 1 * (27013224753289836215021316093120100000000 : Int) = (36776149108054466709976613622978358295201 : Int) * 6753306188322459053755329023280025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082E0LogArgument / pow2z (2 : Int)) = N3.frac (36776149108054466709976613622978358295201) (27013224753289836215021316093120100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (27013224753289836215021316093120100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27013224753289836215021316093120099999999 rfl
  have hInt41 : (4 : Int) * 27013224753289836215021316093120100000000 < (36776149108054466709976613622978358295201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2275548311004055269844576496454674885602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G036082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G036082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 36776149108054466709976613622978358295201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G036082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G036082E0LogDown_exact : rdn (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK) = q11EdgeS003G036082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogArgument = N3.frac (36776149108054466709976613622978358295201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54026449506579672430042632186240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36776149108054466709976613622978358295201 : Int) * 1 * (54026449506579672430042632186240200000000 : Int) = (36776149108054466709976613622978358295201 : Int) * 6753306188322459053755329023280025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK) = N3.frac (36776149108054466709976613622978358295201) (54026449506579672430042632186240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54026449506579672430042632186240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748444584799 : Int) * 54026449506579672430042632186240200000000 ≤ (36776149108054466709976613622978358295201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13695854237304522993531356493884039102976 rfl
  have hInt18 : (36776149108054466709976613622978358295201 : Int) * 1099511627776 < ((748444584799 : Int)+1) * 54026449506579672430042632186240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40330595269275149436511275692356160897023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK)) = N3.frac (748444584799) 1099511627776 := root129_rdn_cert (748444584799 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082E0LogDown = N3.frac (748444584799) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748444584799 : Int) * 1099511627776 = (748444584799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK)) = q11EdgeS003G036082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082E0LogUp_exact : rup (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK) = q11EdgeS003G036082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogArgument = N3.frac (36776149108054466709976613622978358295201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54026449506579672430042632186240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36776149108054466709976613622978358295201 : Int) * 1 * (54026449506579672430042632186240200000000 : Int) = (36776149108054466709976613622978358295201 : Int) * 6753306188322459053755329023280025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK) = N3.frac (36776149108054466709976613622978358295201) (54026449506579672430042632186240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54026449506579672430042632186240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748444584800 : Int)-1) * 54026449506579672430042632186240200000000 < (36776149108054466709976613622978358295201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13695854237304522993531356493884039102975 rfl
  have hInt18 : (36776149108054466709976613622978358295201 : Int) * 1099511627776 ≤ (748444584800 : Int) * 54026449506579672430042632186240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40330595269275149436511275692356160897024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK)) = N3.frac (748444584800) 1099511627776 := root129_rup_cert (748444584800 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082E0LogUp = N3.frac (23388893275) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748444584800 : Int) * 34359738368 = (23388893275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082E0LogArgument / pow2z q11EdgeS003G036082E0LogK)) = q11EdgeS003G036082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082E0LogY_exact : logCoordinate q11EdgeS003G036082E0LogDown = q11EdgeS003G036082E0LogY := by
  have hBridge1 : q11EdgeS003G036082E0LogDown = N3.frac (748444584799) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748444584799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-351067042977 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082E0LogDown - (1 : Rat)) = N3.frac (-351067042977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((748444584799 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1847956212575 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082E0LogDown + (1 : Rat)) = N3.frac (1847956212575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-351067042977 : Int) * 1099511627776 * (1847956212575 : Int) = (-351067042977 : Int) * 1099511627776 * (1847956212575 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082E0LogDown - (1 : Rat)) / (q11EdgeS003G036082E0LogDown + (1 : Rat))) = N3.frac (-351067042977) (1847956212575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082E0LogDown = ((q11EdgeS003G036082E0LogDown - (1 : Rat)) / (q11EdgeS003G036082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082E0LogDown = N3.frac (-351067042977) (1847956212575) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt23 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-351067042977 : Int) * 1847956212575 = (-351067042977 : Int) * 1847956212575 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082E0LogDown = q11EdgeS003G036082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082E0LogH0 : Rat := ((5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524 : Rat) / 5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875)
def q11EdgeS003G036082E0LogH1 : Rat := ((1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843 : Rat) / 4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625)
def q11EdgeS003G036082E0LogH2 : Rat := ((89937728778428893166166708471991762771775792889610673923409922453708511264 : Rat) / 438069223963236745653265306906058734819555949059331569244309253178466796875)
def q11EdgeS003G036082E0LogH3 : Rat := ((131987365617366564016783025049891679314561304520887 : Rat) / 897960908513572623229433112486228235160168842578125)
def q11EdgeS003G036082E0LogH4 : Rat := ((38673596417521457354639636 : Rat) / 338079274195859320224931875)
def q11EdgeS003G036082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082E0LogP1 : Rat := ((123248068664614765022529 : Rat) / 3414942163594538588130625)
def q11EdgeS003G036082E0LogP2 : Rat := ((15190086429557595948314137333895437081877555841 : Rat) / 11661829980695748353629001460860106950132062890625)
def q11EdgeS003G036082E0LogP3 : Rat := ((1872148815291547518406673425814539143821178220705033024058211820541889 : Rat) / 39824474905748795059387755173278066801777813550848324476755386652587890625)
def q11EdgeS003G036082E0LogP4 : Rat := ((230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281 : Rat) / 135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625)
def q11EdgeS003G036082E0LogP5 : Rat := ((28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649 : Rat) / 464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625)
def q11EdgeS003G036082E0LogP6 : Rat := ((3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321 : Rat) / 1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625)
theorem q11EdgeS003G036082E0LogH6_exact : hsum (q11EdgeS003G036082E0LogY ^ 2) 6 0 = q11EdgeS003G036082E0LogH6 := by
  have hBridge1 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt2 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge6 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge8 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082E0LogH5_exact : hsum (q11EdgeS003G036082E0LogY ^ 2) 5 1 = q11EdgeS003G036082E0LogH5 := by
  have hBridge1 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt2 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge6 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge8 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123248068664614765022529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3414942163594538588130625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH6)) = q11EdgeS003G036082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 5 0 q11EdgeS003G036082E0LogH6 q11EdgeS003G036082E0LogH5 q11EdgeS003G036082E0LogH6_exact hBridge32
theorem q11EdgeS003G036082E0LogH4_exact : hsum (q11EdgeS003G036082E0LogY ^ 2) 4 2 = q11EdgeS003G036082E0LogH4 := by
  have hBridge1 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt2 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge6 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge8 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogH4 = N3.frac (38673596417521457354639636) (338079274195859320224931875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37564363799539924469436875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123248068664614765022529 : Int) * (1 : Int) * (37564363799539924469436875 : Int) = (123248068664614765022529 : Int) * 3414942163594538588130625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH5) = N3.frac (123248068664614765022529) (37564363799539924469436875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37564363799539924469436875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338079274195859320224931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37564363799539924469436875 + (123248068664614765022529 : Int) * 9) * (338079274195859320224931875 : Int) = (38673596417521457354639636 : Int) * 9 * 37564363799539924469436875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH5)) = N3.frac (38673596417521457354639636) (338079274195859320224931875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338079274195859320224931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338079274195859320224931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38673596417521457354639636 : Int) * 338079274195859320224931875 = (38673596417521457354639636 : Int) * 338079274195859320224931875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH5)) = q11EdgeS003G036082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 4 1 q11EdgeS003G036082E0LogH5 q11EdgeS003G036082E0LogH4 q11EdgeS003G036082E0LogH5_exact hBridge32
theorem q11EdgeS003G036082E0LogH3_exact : hsum (q11EdgeS003G036082E0LogY ^ 2) 3 3 = q11EdgeS003G036082E0LogH3 := by
  have hBridge1 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt2 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge6 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge8 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogH3 = N3.frac (131987365617366564016783025049891679314561304520887) (897960908513572623229433112486228235160168842578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E0LogH4 = N3.frac (38673596417521457354639636) (338079274195859320224931875) := rfl
  have hInt19 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338079274195859320224931875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128280129787653231889919016069461176451452691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123248068664614765022529 : Int) * (38673596417521457354639636 : Int) * (128280129787653231889919016069461176451452691796875 : Int) = (529605118530476018123429854347214694729801817716 : Int) * 3414942163594538588130625 * 338079274195859320224931875 := rfl
  have hBridge23 : ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH4) = N3.frac (529605118530476018123429854347214694729801817716) (128280129787653231889919016069461176451452691796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128280129787653231889919016069461176451452691796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (897960908513572623229433112486228235160168842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128280129787653231889919016069461176451452691796875 + (529605118530476018123429854347214694729801817716 : Int) * 7) * (897960908513572623229433112486228235160168842578125 : Int) = (131987365617366564016783025049891679314561304520887 : Int) * 7 * 128280129787653231889919016069461176451452691796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH4)) = N3.frac (131987365617366564016783025049891679314561304520887) (897960908513572623229433112486228235160168842578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (897960908513572623229433112486228235160168842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (897960908513572623229433112486228235160168842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131987365617366564016783025049891679314561304520887 : Int) * 897960908513572623229433112486228235160168842578125 = (131987365617366564016783025049891679314561304520887 : Int) * 897960908513572623229433112486228235160168842578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH4)) = q11EdgeS003G036082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 3 2 q11EdgeS003G036082E0LogH4 q11EdgeS003G036082E0LogH3 q11EdgeS003G036082E0LogH4_exact hBridge32
theorem q11EdgeS003G036082E0LogH2_exact : hsum (q11EdgeS003G036082E0LogY ^ 2) 2 4 = q11EdgeS003G036082E0LogH2 := by
  have hBridge1 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt2 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge6 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge8 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogH2 = N3.frac (89937728778428893166166708471991762771775792889610673923409922453708511264) (438069223963236745653265306906058734819555949059331569244309253178466796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E0LogH3 = N3.frac (131987365617366564016783025049891679314561304520887) (897960908513572623229433112486228235160168842578125) := rfl
  have hInt19 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (897960908513572623229433112486228235160168842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123248068664614765022529 : Int) * (131987365617366564016783025049891679314561304520887 : Int) * (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) = (2323883985781544035513647090780015807864603077744360074548071818015151889 : Int) * 3414942163594538588130625 * 897960908513572623229433112486228235160168842578125 := rfl
  have hBridge23 : ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH3) = N3.frac (2323883985781544035513647090780015807864603077744360074548071818015151889) (438069223963236745653265306906058734819555949059331569244309253178466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438069223963236745653265306906058734819555949059331569244309253178466796875 + (2323883985781544035513647090780015807864603077744360074548071818015151889 : Int) * 5) * (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) = (89937728778428893166166708471991762771775792889610673923409922453708511264 : Int) * 5 * 438069223963236745653265306906058734819555949059331569244309253178466796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH3)) = N3.frac (89937728778428893166166708471991762771775792889610673923409922453708511264) (438069223963236745653265306906058734819555949059331569244309253178466796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89937728778428893166166708471991762771775792889610673923409922453708511264 : Int) * 438069223963236745653265306906058734819555949059331569244309253178466796875 = (89937728778428893166166708471991762771775792889610673923409922453708511264 : Int) * 438069223963236745653265306906058734819555949059331569244309253178466796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH3)) = q11EdgeS003G036082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 2 3 q11EdgeS003G036082E0LogH3 q11EdgeS003G036082E0LogH2 q11EdgeS003G036082E0LogH3_exact hBridge32
theorem q11EdgeS003G036082E0LogH1_exact : hsum (q11EdgeS003G036082E0LogY ^ 2) 1 5 = q11EdgeS003G036082E0LogH1 := by
  have hBridge1 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt2 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge6 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge8 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogH1 = N3.frac (1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843) (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E0LogH2 = N3.frac (89937728778428893166166708471991762771775792889610673923409922453708511264) (438069223963236745653265306906058734819555949059331569244309253178466796875) := rfl
  have hInt19 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (438069223963236745653265306906058734819555949059331569244309253178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1495981063485196182600824006229240346748010396939480715385885131738399064996592198240382537841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123248068664614765022529 : Int) * (89937728778428893166166708471991762771775792889610673923409922453708511264 : Int) * (1495981063485196182600824006229240346748010396939480715385885131738399064996592198240382537841796875 : Int) = (11084651372023303636843912777583434309612575674477672480740858743558145931504445687182812010266656 : Int) * 3414942163594538588130625 * 438069223963236745653265306906058734819555949059331569244309253178466796875 := rfl
  have hBridge23 : ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH2) = N3.frac (11084651372023303636843912777583434309612575674477672480740858743558145931504445687182812010266656) (1495981063485196182600824006229240346748010396939480715385885131738399064996592198240382537841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1495981063485196182600824006229240346748010396939480715385885131738399064996592198240382537841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1495981063485196182600824006229240346748010396939480715385885131738399064996592198240382537841796875 + (11084651372023303636843912777583434309612575674477672480740858743558145931504445687182812010266656 : Int) * 3) * (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 : Int) = (1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843 : Int) * 3 * 1495981063485196182600824006229240346748010396939480715385885131738399064996592198240382537841796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH2)) = N3.frac (1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843) (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843 : Int) * 4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 = (1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843 : Int) * 4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH2)) = q11EdgeS003G036082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 1 4 q11EdgeS003G036082E0LogH2 q11EdgeS003G036082E0LogH1 q11EdgeS003G036082E0LogH2_exact hBridge32
theorem q11EdgeS003G036082E0LogH0_exact : hsum (q11EdgeS003G036082E0LogY ^ 2) 0 6 = q11EdgeS003G036082E0LogH0 := by
  have hBridge1 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt2 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge6 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge8 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082E0LogH0 = N3.frac (5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524) (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082E0LogH1 = N3.frac (1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843) (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625) := rfl
  have hInt19 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123248068664614765022529 : Int) * (1529235017601266093511355744561990649676848123962913732828107707969073502791105535301930973872596843 : Int) * (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) = (62825087484551404088823465243674500210307044248088816805534980582227528727478405562713831859476304631341205886854209758649 : Int) * 3414942163594538588130625 * 4487943190455588547802472018687721040244031190818442146157655395215197194989776594721147613525390625 := rfl
  have hBridge23 : ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH1) = N3.frac (62825087484551404088823465243674500210307044248088816805534980582227528727478405562713831859476304631341205886854209758649) (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 + (62825087484551404088823465243674500210307044248088816805534980582227528727478405562713831859476304631341205886854209758649 : Int) * 1) * (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) = (5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524 : Int) * 1 * 5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH1)) = N3.frac (5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524) (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524 : Int) * 5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 = (5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524 : Int) * 5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082E0LogY ^ 2) * q11EdgeS003G036082E0LogH1)) = q11EdgeS003G036082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 0 5 q11EdgeS003G036082E0LogH1 q11EdgeS003G036082E0LogH0 q11EdgeS003G036082E0LogH1_exact hBridge32
theorem q11EdgeS003G036082E0LogP0_exact : (q11EdgeS003G036082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082E0LogP0 := by
  have hBridge1 : q11EdgeS003G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082E0LogP1_exact : (q11EdgeS003G036082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082E0LogP1 := by
  have hBridge1 : q11EdgeS003G036082E0LogP1 = N3.frac (123248068664614765022529) (3414942163594538588130625) := rfl
  have hBridge2 : q11EdgeS003G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt4 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge8 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge10 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123248068664614765022529 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1 * 3414942163594538588130625 := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogP0 * (q11EdgeS003G036082E0LogY ^ 2)) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123248068664614765022529 : Int) * 3414942163594538588130625 = (123248068664614765022529 : Int) * 3414942163594538588130625 := rfl
  have hBridge19 : (q11EdgeS003G036082E0LogP0 * (q11EdgeS003G036082E0LogY ^ 2)) = q11EdgeS003G036082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 0 q11EdgeS003G036082E0LogP0 q11EdgeS003G036082E0LogP1 q11EdgeS003G036082E0LogP0_exact hBridge19
theorem q11EdgeS003G036082E0LogP2_exact : (q11EdgeS003G036082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082E0LogP2 := by
  have hBridge1 : q11EdgeS003G036082E0LogP2 = N3.frac (15190086429557595948314137333895437081877555841) (11661829980695748353629001460860106950132062890625) := rfl
  have hBridge2 : q11EdgeS003G036082E0LogP1 = N3.frac (123248068664614765022529) (3414942163594538588130625) := rfl
  have hBridge3 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt4 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge8 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge10 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge9.trans hBridge8
  have hInt11 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11661829980695748353629001460860106950132062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123248068664614765022529 : Int) * (123248068664614765022529 : Int) * (11661829980695748353629001460860106950132062890625 : Int) = (15190086429557595948314137333895437081877555841 : Int) * 3414942163594538588130625 * 3414942163594538588130625 := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogP1 * (q11EdgeS003G036082E0LogY ^ 2)) = N3.frac (15190086429557595948314137333895437081877555841) (11661829980695748353629001460860106950132062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11661829980695748353629001460860106950132062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11661829980695748353629001460860106950132062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15190086429557595948314137333895437081877555841 : Int) * 11661829980695748353629001460860106950132062890625 = (15190086429557595948314137333895437081877555841 : Int) * 11661829980695748353629001460860106950132062890625 := rfl
  have hBridge19 : (q11EdgeS003G036082E0LogP1 * (q11EdgeS003G036082E0LogY ^ 2)) = q11EdgeS003G036082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 1 q11EdgeS003G036082E0LogP1 q11EdgeS003G036082E0LogP2 q11EdgeS003G036082E0LogP1_exact hBridge19
theorem q11EdgeS003G036082E0LogP3_exact : (q11EdgeS003G036082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082E0LogP3 := by
  have hBridge1 : q11EdgeS003G036082E0LogP3 = N3.frac (1872148815291547518406673425814539143821178220705033024058211820541889) (39824474905748795059387755173278066801777813550848324476755386652587890625) := rfl
  have hBridge2 : q11EdgeS003G036082E0LogP2 = N3.frac (15190086429557595948314137333895437081877555841) (11661829980695748353629001460860106950132062890625) := rfl
  have hBridge3 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt4 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge8 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge10 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge9.trans hBridge8
  have hInt11 : (11661829980695748353629001460860106950132062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39824474905748795059387755173278066801777813550848324476755386652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15190086429557595948314137333895437081877555841 : Int) * (123248068664614765022529 : Int) * (39824474905748795059387755173278066801777813550848324476755386652587890625 : Int) = (1872148815291547518406673425814539143821178220705033024058211820541889 : Int) * 11661829980695748353629001460860106950132062890625 * 3414942163594538588130625 := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogP2 * (q11EdgeS003G036082E0LogY ^ 2)) = N3.frac (1872148815291547518406673425814539143821178220705033024058211820541889) (39824474905748795059387755173278066801777813550848324476755386652587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39824474905748795059387755173278066801777813550848324476755386652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39824474905748795059387755173278066801777813550848324476755386652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1872148815291547518406673425814539143821178220705033024058211820541889 : Int) * 39824474905748795059387755173278066801777813550848324476755386652587890625 = (1872148815291547518406673425814539143821178220705033024058211820541889 : Int) * 39824474905748795059387755173278066801777813550848324476755386652587890625 := rfl
  have hBridge19 : (q11EdgeS003G036082E0LogP2 * (q11EdgeS003G036082E0LogY ^ 2)) = q11EdgeS003G036082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 2 q11EdgeS003G036082E0LogP2 q11EdgeS003G036082E0LogP3 q11EdgeS003G036082E0LogP2_exact hBridge19
theorem q11EdgeS003G036082E0LogP4_exact : (q11EdgeS003G036082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082E0LogP4 := by
  have hBridge1 : q11EdgeS003G036082E0LogP4 = N3.frac (230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281) (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625) := rfl
  have hBridge2 : q11EdgeS003G036082E0LogP3 = N3.frac (1872148815291547518406673425814539143821178220705033024058211820541889) (39824474905748795059387755173278066801777813550848324476755386652587890625) := rfl
  have hBridge3 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt4 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge8 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge10 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge9.trans hBridge8
  have hInt11 : (39824474905748795059387755173278066801777813550848324476755386652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1872148815291547518406673425814539143821178220705033024058211820541889 : Int) * (123248068664614765022529 : Int) * (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 : Int) = (230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281 : Int) * 39824474905748795059387755173278066801777813550848324476755386652587890625 * 3414942163594538588130625 := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogP3 * (q11EdgeS003G036082E0LogY ^ 2)) = N3.frac (230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281) (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281 : Int) * 135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 = (230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281 : Int) * 135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 := rfl
  have hBridge19 : (q11EdgeS003G036082E0LogP3 * (q11EdgeS003G036082E0LogY ^ 2)) = q11EdgeS003G036082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 3 q11EdgeS003G036082E0LogP3 q11EdgeS003G036082E0LogP4 q11EdgeS003G036082E0LogP3_exact hBridge19
theorem q11EdgeS003G036082E0LogP5_exact : (q11EdgeS003G036082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082E0LogP5 := by
  have hBridge1 : q11EdgeS003G036082E0LogP5 = N3.frac (28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649) (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625) := rfl
  have hBridge2 : q11EdgeS003G036082E0LogP4 = N3.frac (230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281) (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625) := rfl
  have hBridge3 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt4 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge8 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge10 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge9.trans hBridge8
  have hInt11 : (135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230738725737429833336014839130470983157993165449762235639513108152502016749129184496073217281 : Int) * (123248068664614765022529 : Int) * (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 : Int) = (28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649 : Int) * 135998278498654198418256727839021849704364581539952792307807739248945369545144745294580230712890625 * 3414942163594538588130625 := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogP4 * (q11EdgeS003G036082E0LogY ^ 2)) = N3.frac (28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649) (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649 : Int) * 464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 = (28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649 : Int) * 464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 := rfl
  have hBridge19 : (q11EdgeS003G036082E0LogP4 * (q11EdgeS003G036082E0LogY ^ 2)) = q11EdgeS003G036082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 4 q11EdgeS003G036082E0LogP4 q11EdgeS003G036082E0LogP5 q11EdgeS003G036082E0LogP4_exact hBridge19
theorem q11EdgeS003G036082E0LogP6_exact : (q11EdgeS003G036082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082E0LogP6 := by
  have hBridge1 : q11EdgeS003G036082E0LogP6 = N3.frac (3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321) (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625) := rfl
  have hBridge2 : q11EdgeS003G036082E0LogP5 = N3.frac (28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649) (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625) := rfl
  have hBridge3 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hInt4 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge8 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge10 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge9.trans hBridge8
  have hInt11 : (464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28438102313272466231805516880904573664721051520526512908497010610318245426351115508872852460267939231517787477123649 : Int) * (123248068664614765022529 : Int) * (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 : Int) = (3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321 : Int) * 464426255421326785422258211012640484292980821522989624345121745047931103907078469082259933267611649694782643222808837890625 * 3414942163594538588130625 := rfl
  have hBridge15 : (q11EdgeS003G036082E0LogP5 * (q11EdgeS003G036082E0LogY ^ 2)) = N3.frac (3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321) (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321 : Int) * 1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 = (3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321 : Int) * 1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 := rfl
  have hBridge19 : (q11EdgeS003G036082E0LogP5 * (q11EdgeS003G036082E0LogY ^ 2)) = q11EdgeS003G036082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0LogY ^ 2) 5 q11EdgeS003G036082E0LogP5 q11EdgeS003G036082E0LogP6 q11EdgeS003G036082E0LogP5_exact hBridge19
def q11EdgeS003G036082E0LogPositive : QI := ⟨((1863471351987 : Rat) / 1099511627776), ((1863471353905 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082E0LogPositive_exact : logPos q11EdgeS003G036082E0LogArgument q11EdgeS003G036082E0LogK = q11EdgeS003G036082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082E0LogArgument q11EdgeS003G036082E0LogK q11EdgeS003G036082E0LogDown q11EdgeS003G036082E0LogUp q11EdgeS003G036082E0LogY q11EdgeS003G036082E0LogH0 q11EdgeS003G036082E0LogP6 q11EdgeS003G036082E0LogPositive
    q11EdgeS003G036082E0LogDown_exact q11EdgeS003G036082E0LogUp_exact q11EdgeS003G036082E0LogY_exact q11EdgeS003G036082E0LogH0_exact q11EdgeS003G036082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E0LogDown = N3.frac (748444584799) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082E0LogUp = N3.frac (23388893275) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G036082E0LogY = N3.frac (-351067042977) (1847956212575) := rfl
  have hBridge7 : q11EdgeS003G036082E0LogH0 = N3.frac (5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524) (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875) := rfl
  have hBridge8 : q11EdgeS003G036082E0LogP6 = N3.frac (3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321) (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (748444584799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748444584798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1847956212575 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847956212574 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-351067042977 : Int) * 1 < (0 : Int) * 1847956212575 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351067042976 rfl
  have hBridge16 : q11EdgeS003G036082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082E0LogY) = N3.frac (351067042977) (1847956212575) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-351067042977) (1847956212575))
  have hInt18 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-351067042977 : Int) * (5171513897119146043733663786382719827433096081000974684601874176109469671705341565467573097803204451273950281337751426555524 : Int) * (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 : Int) = (-1815548091576080000624985666035690849027604765460939452778015181518969655893257228244468943826366601383709605818961621119111203184754948 : Int) * 1847956212575 * 5108688809634594639644840321139045327222789036752885867796339195527242142977863159904859265943728146642609075450897216796875 := rfl
  have hBridge22 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0) = N3.frac (-1815548091576080000624985666035690849027604765460939452778015181518969655893257228244468943826366601383709605818961621119111203184754948) (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1815548091576080000624985666035690849027604765460939452778015181518969655893257228244468943826366601383709605818961621119111203184754948 : Int) * (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 : Int) = (-3631096183152160001249971332071381698055209530921878905556030363037939311786514456488937887652733202767419211637923242238222406369509896 : Int) * 1 * 9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) = N3.frac (-3631096183152160001249971332071381698055209530921878905556030363037939311786514456488937887652733202767419211637923242238222406369509896) (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2930837858840704106127587794065727705800195360719157566086367401906606667463365739990502792214404970555088400603637395384752606386816150314842164516448974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351067042977 : Int) * (3504941186597544907287488639950449315782822062247024645709438964153373633242307687399947116004720806686016776656935256735473090149603688321 : Int) * (2930837858840704106127587794065727705800195360719157566086367401906606667463365739990502792214404970555088400603637395384752606386816150314842164516448974609375 : Int) = (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617 : Int) * 1847956212575 * 1585988801518615499128711975165956107665483254865946301187816391140556009320390777003583078102363986450469589587124579211704813566267490386962890625 := rfl
  have hBridge32 : ((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) = N3.frac (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617) (2930837858840704106127587794065727705800195360719157566086367401906606667463365739990502792214404970555088400603637395384752606386816150314842164516448974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1847956212575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-351067042977 : Int) * (-351067042977 : Int) * (3414942163594538588130625 : Int) = (123248068664614765022529 : Int) * 1847956212575 * 1847956212575 := rfl
  have hBridge37 : (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) = N3.frac (123248068664614765022529) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082E0LogY ^ 2) = (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogY) := pow_two q11EdgeS003G036082E0LogY
  have hBridge39 : (q11EdgeS003G036082E0LogY ^ 2) = N3.frac (123248068664614765022529) (3414942163594538588130625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3414942163594538588130625 - (123248068664614765022529 : Int) * 1) * (3414942163594538588130625 : Int) = (3291694094929923823108096 : Int) * 1 * 3414942163594538588130625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2)) = N3.frac (3291694094929923823108096) (3414942163594538588130625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2930837858840704106127587794065727705800195360719157566086367401906606667463365739990502792214404970555088400603637395384752606386816150314842164516448974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3414942163594538588130625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2825061512312177703090596473131983869442915590862756179591027999444931669690445532868681533032455750776026469453173749915281458692913889280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3291694094929923823108096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617 : Int) * 3414942163594538588130625 * (2825061512312177703090596473131983869442915590862756179591027999444931669690445532868681533032455750776026469453173749915281458692913889280000000000000000000000 : Int) = (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617 : Int) * 2930837858840704106127587794065727705800195360719157566086367401906606667463365739990502792214404970555088400603637395384752606386816150314842164516448974609375 * (3291694094929923823108096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))) = N3.frac (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617) (2825061512312177703090596473131983869442915590862756179591027999444931669690445532868681533032455750776026469453173749915281458692913889280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2825061512312177703090596473131983869442915590862756179591027999444931669690445532868681533032455750776026469453173749915281458692913889280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617 : Int) * (1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 : Int) = (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617 : Int) * 1 * 2825061512312177703090596473131983869442915590862756179591027999444931669690445532868681533032455750776026469453173749915281458692913889280000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2)))) = N3.frac (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617) (1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G036082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G036082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((23388893275 : Int) * 1099511627776 - (748444584799 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G036082E0LogUp - q11EdgeS003G036082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748444584799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (748444584799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (748444584799 : Int) = (1 : Int) * 1099511627776 * (748444584799 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082E0LogUp - q11EdgeS003G036082E0LogDown) / q11EdgeS003G036082E0LogDown) = N3.frac (1) (748444584799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3631096183152160001249971332071381698055209530921878905556030363037939311786514456488937887652733202767419211637923242238222406369509896 : Int) * 1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 - (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617 : Int) * 9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125) * (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 : Int) = (-1195245789127487566428378387965920753599280389760392057805069455843329561323919454411405950462525649325446418825688163917961125996101443530564540132430778909359 : Int) * 9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 * 1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) = N3.frac (-1195245789127487566428378387965920753599280389760392057805069455843329561323919454411405950462525649325446418825688163917961125996101443530564540132430778909359) (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1195245789127487566428378387965920753599280389760392057805069455843329561323919454411405950462525649325446418825688163917961125996101443530564540132430778909359 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000) * (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 : Int) = (5266759504025596384298042557481737440995434677447712341217598737816786159832338200481511551723341844008550653083251966236927659425137423933081768177716602944849 : Int) * 3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) + ((q11EdgeS003G036082E0LogK : Rat) * L2.lo)) = N3.frac (5266759504025596384298042557481737440995434677447712341217598737816786159832338200481511551723341844008550653083251966236927659425137423933081768177716602944849) (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3631096183152160001249971332071381698055209530921878905556030363037939311786514456488937887652733202767419211637923242238222406369509896 : Int) * 1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 + (1230469338187097674369384254855883669094388237325219970485653807482990783721015868747094715561956523975725960675563300161458860059977913407306219971617 : Int) * 9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125) * (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) = (-5976228918567112392025743103703150161166961228725419067870507928532264041993800030194680639876544504264188566662469684727413026428412296333308605701417055171221 : Int) * 9440633223876630679973476062992756912845876771586095444454165141216544770772298637044405326431766548945100069186562431137561798095703125 * 1412530756156088851545298236565991934721457795431378089795513999722465834845222766434340766516227875388013234726586874957640729346456944640000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) = N3.frac (-5976228918567112392025743103703150161166961228725419067870507928532264041993800030194680639876544504264188566662469684727413026428412296333308605701417055171221) (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748444584799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5976228918567112392025743103703150161166961228725419067870507928532264041993800030194680639876544504264188566662469684727413026428412296333308605701417055171221 : Int) * 748444584799 + (1 : Int) * 15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000) * (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) = (-5976228918546352220019301542047262124385908952590736974803034857437344247381315790095052178150412743636070734110417978821951971470640479373308605701417055171221 : Int) * 15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 * 748444584799 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) + ((q11EdgeS003G036082E0LogUp - q11EdgeS003G036082E0LogDown) / q11EdgeS003G036082E0LogDown)) = N3.frac (-5976228918546352220019301542047262124385908952590736974803034857437344247381315790095052178150412743636070734110417978821951971470640479373308605701417055171221) (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5976228918546352220019301542047262124385908952590736974803034857437344247381315790095052178150412743636070734110417978821951971470640479373308605701417055171221 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000) * (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Int) = (26333797547219067533659416700144179780688661225256462754156114218112469835363224446360376705328817074326247870729318191840296392381531224818525079917752933272939 : Int) * 15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) + ((q11EdgeS003G036082E0LogUp - q11EdgeS003G036082E0LogDown) / q11EdgeS003G036082E0LogDown)) + ((q11EdgeS003G036082E0LogK : Rat) * L2.hi)) = N3.frac (26333797547219067533659416700144179780688661225256462754156114218112469835363224446360376705328817074326247870729318191840296392381531224818525079917752933272939) (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1863471351987 : Int) * 3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 ≤ (5266759504025596384298042557481737440995434677447712341217598737816786159832338200481511551723341844008550653083251966236927659425137423933081768177716602944849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1608011408047733560404089511042962098656391497170810888037024573985650453268108049136079286044315028549793863803940899361084376668886425893459354711999144525824 rfl
  have hInt115 : (5266759504025596384298042557481737440995434677447712341217598737816786159832338200481511551723341844008550653083251966236927659425137423933081768177716602944849 : Int) * 1099511627776 < ((1863471351987 : Int)+1) * 3107567663543395473399656120445182256387207149949031797550130799389424836659490086155549686335701325853629116398491124906809604562205278208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1499556255495661912995566609402220157730815652778220909513106225403774383391382037019470400291386297303835252594550225545725227893318852314540645288000855474175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) + ((q11EdgeS003G036082E0LogK : Rat) * L2.lo))) = N3.frac (1863471351987) 1099511627776 := root129_rdn_cert (1863471351987 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1863471353905 : Int)-1) * 15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 < (26333797547219067533659416700144179780688661225256462754156114218112469835363224446360376705328817074326247870729318191840296392381531224818525079917752933272939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8967641631927883696186231937843797143790824012659897927312626375397421832995288287980163013844134493189344832870979204300177388403786199689015863127871181553663 rfl
  have hInt119 : (26333797547219067533659416700144179780688661225256462754156114218112469835363224446360376705328817074326247870729318191840296392381531224818525079917752933272939 : Int) * 1099511627776 ≤ (1863471353905 : Int) * 15537838317716977366998280602225911281936035749745158987750653996947124183297450430777748431678506629268145581992455624534048022811026391040000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6570196685789093670812048664382114138145211737085261060438027621549702350302162142797585417834372136078800749121476420233870634407240191350984136872128818446336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) + ((q11EdgeS003G036082E0LogUp - q11EdgeS003G036082E0LogDown) / q11EdgeS003G036082E0LogDown)) + ((q11EdgeS003G036082E0LogK : Rat) * L2.hi))) = N3.frac (1863471353905) 1099511627776 := root129_rup_cert (1863471353905 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082E0LogPositive.lo = N3.frac (1863471351987) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G036082E0LogPositive.hi = N3.frac (1863471353905) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1863471351987 : Int) * 1099511627776 = (1863471351987 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) + ((q11EdgeS003G036082E0LogK : Rat) * L2.lo))) = q11EdgeS003G036082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1863471353905 : Int) * 1099511627776 = (1863471353905 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082E0LogY * q11EdgeS003G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082E0LogY) * q11EdgeS003G036082E0LogP6) / ((1 : Rat) - (q11EdgeS003G036082E0LogY ^ 2))))) + ((q11EdgeS003G036082E0LogUp - q11EdgeS003G036082E0LogDown) / q11EdgeS003G036082E0LogDown)) + ((q11EdgeS003G036082E0LogK : Rat) * L2.hi))) = q11EdgeS003G036082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082E0LogValue : QI := ⟨((1863471351987 : Rat) / 1099511627776), ((1863471353905 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082E0LogValue_exact : logI q11EdgeS003G036082E0LogArgument = q11EdgeS003G036082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082E0LogArgument q11EdgeS003G036082E0LogK q11EdgeS003G036082E0LogPositive q11EdgeS003G036082E0LogValue q11EdgeS003G036082E0LogK_exact q11EdgeS003G036082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E0LogArgument = N3.frac (36776149108054466709976613622978358295201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (36776149108054466709976613622978358295201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36776149108054466709976613622978358295200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082E0LogPositive.lo = N3.frac (1863471351987) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082E0LogPositive.hi = N3.frac (1863471353905) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082E0LogValue.lo = N3.frac (1863471351987) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082E0LogValue.hi = N3.frac (1863471353905) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1863471351987 : Int) * 1099511627776 = (1863471351987 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082E0LogPositive.lo = q11EdgeS003G036082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1863471353905 : Int) * 1099511627776 = (1863471353905 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082E0LogPositive.hi = q11EdgeS003G036082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082E0AtanMagnitude : Rat := ((187391164002014013649 : Rat) / 40751696431250000000)
def q11EdgeS003G036082E0AtanReduced : Rat := ((40751696431250000000 : Rat) / 187391164002014013649)
def q11EdgeS003G036082E0AtanRatio : Rat := ((-24384378277014013649 : Rat) / 790316352439306054596)
def q11EdgeS003G036082E0AtanDown : Rat := ((-33924272691 : Rat) / 1099511627776)
def q11EdgeS003G036082E0AtanUp : Rat := ((-16962136345 : Rat) / 549755813888)
def q11EdgeS003G036082E0AtanIndex : Nat := 1
theorem q11EdgeS003G036082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082E0AtanArgument = q11EdgeS003G036082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082E0AtanArgument = N3.frac (187391164002014013649) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (187391164002014013649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187391164002014013649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082E0AtanMagnitude = N3.frac (187391164002014013649) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187391164002014013649 : Int) * 40751696431250000000 = (187391164002014013649 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082E0AtanArgument = q11EdgeS003G036082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082E0AtanMagnitude = q11EdgeS003G036082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G036082E0AtanMagnitude = N3.frac (187391164002014013649) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (187391164002014013649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146639467570764013648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (187391164002014013649 : Int) = (40751696431250000000 : Int) * 1 * (187391164002014013649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082E0AtanMagnitude) = N3.frac (40751696431250000000) (187391164002014013649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082E0AtanReduced = N3.frac (40751696431250000000) (187391164002014013649) := rfl
  have hInt14 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 187391164002014013649 = (40751696431250000000 : Int) * 187391164002014013649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082E0AtanMagnitude) = q11EdgeS003G036082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082E0AtanIndex_exact : atIdx q11EdgeS003G036082E0AtanReduced = q11EdgeS003G036082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G036082E0AtanReduced = N3.frac (40751696431250000000) (187391164002014013649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (187391164002014013649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187391164002014013648 rfl
  have hInt12 : (1 : Int) * 187391164002014013649 ≤ (40751696431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138622407447985986351 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (187391164002014013649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187391164002014013648 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40751696431250000000 : Int) * 8 < (3 : Int) * 187391164002014013649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236159920556042040946 rfl
  have hBridge25 : q11EdgeS003G036082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082E0AtanIndex]
theorem q11EdgeS003G036082E0AtanRatio_exact : (q11EdgeS003G036082E0AtanReduced - (q11EdgeS003G036082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082E0AtanReduced * ((q11EdgeS003G036082E0AtanIndex : Rat) / 4)) = q11EdgeS003G036082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G036082E0AtanReduced = N3.frac (40751696431250000000) (187391164002014013649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (749564656008056054596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 4 - (1 : Int) * 187391164002014013649) * (749564656008056054596 : Int) = (-24384378277014013649 : Int) * 187391164002014013649 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082E0AtanReduced - ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-24384378277014013649) (749564656008056054596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (1 : Int) * (187391164002014013649 : Int) = (10187924107812500000 : Int) * 187391164002014013649 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082E0AtanReduced * ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (10187924107812500000) (187391164002014013649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 187391164002014013649 + (10187924107812500000 : Int) * 1) * (187391164002014013649 : Int) = (197579088109826513649 : Int) * 1 * 187391164002014013649 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082E0AtanReduced * ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (197579088109826513649) (187391164002014013649) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (749564656008056054596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (187391164002014013649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790316352439306054596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197579088109826513649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-24384378277014013649 : Int) * 187391164002014013649 * (790316352439306054596 : Int) = (-24384378277014013649 : Int) * 749564656008056054596 * (197579088109826513649 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082E0AtanReduced - ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082E0AtanReduced * ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-24384378277014013649) (790316352439306054596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082E0AtanRatio = N3.frac (-24384378277014013649) (790316352439306054596) := rfl
  have hInt35 : (790316352439306054596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (790316352439306054596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-24384378277014013649 : Int) * 790316352439306054596 = (-24384378277014013649 : Int) * 790316352439306054596 := rfl
  have hBridge38 : ((q11EdgeS003G036082E0AtanReduced - ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082E0AtanReduced * ((q11EdgeS003G036082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082E0AtanDown_exact : rdn q11EdgeS003G036082E0AtanRatio = q11EdgeS003G036082E0AtanDown := by
  have hBridge1 : q11EdgeS003G036082E0AtanRatio = N3.frac (-24384378277014013649) (790316352439306054596) := rfl
  have hInt2 : 0 < (790316352439306054596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-33924272691 : Int) * 790316352439306054596 ≤ (-24384378277014013649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 642069230946966323212 rfl
  have hInt4 : (-24384378277014013649 : Int) * 1099511627776 < ((-33924272691 : Int)+1) * 790316352439306054596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148247121492339731383 rfl
  have hBridge5 : (rdn q11EdgeS003G036082E0AtanRatio) = N3.frac (-33924272691) 1099511627776 := root129_rdn_cert (-33924272691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33924272691 : Int) * 1099511627776 = (-33924272691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082E0AtanRatio) = q11EdgeS003G036082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082E0AtanUp_exact : rup q11EdgeS003G036082E0AtanRatio = q11EdgeS003G036082E0AtanUp := by
  have hBridge1 : q11EdgeS003G036082E0AtanRatio = N3.frac (-24384378277014013649) (790316352439306054596) := rfl
  have hInt2 : 0 < (790316352439306054596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-33924272690 : Int)-1) * 790316352439306054596 < (-24384378277014013649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642069230946966323211 rfl
  have hInt4 : (-24384378277014013649 : Int) * 1099511627776 ≤ (-33924272690 : Int) * 790316352439306054596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148247121492339731384 rfl
  have hBridge5 : (rup q11EdgeS003G036082E0AtanRatio) = N3.frac (-33924272690) 1099511627776 := root129_rup_cert (-33924272690 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082E0AtanUp = N3.frac (-16962136345) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33924272690 : Int) * 549755813888 = (-16962136345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082E0AtanRatio) = q11EdgeS003G036082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082E0AtanH0 : Rat := ((993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G036082E0AtanH1 : Rat := ((821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G036082E0AtanH2 : Rat := ((135954783621399358464592930732827608765064312446572752141841954461409684277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G036082E0AtanH3 : Rat := ((16064623938610270850377088354985422398752733807095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G036082E0AtanH4 : Rat := ((13287826309262400966334607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082E0AtanP1 : Rat := ((1150856277613328381481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082E0AtanP2 : Rat := ((1324470171722006364755490516004103063753361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082E0AtanP3 : Rat := ((1524274811637874070654928128922756489164528746343959259103907641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082E0AtanP4 : Rat := ((1754221235781321028302878984589103660666054335045256644283240032380716144857038796321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082E0AtanP5 : Rat := ((2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082E0AtanP6 : Rat := ((2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082E0AtanH6_exact : hsum (-q11EdgeS003G036082E0AtanDown ^ 2) 6 0 = q11EdgeS003G036082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge8 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (-1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082E0AtanH5_exact : hsum (-q11EdgeS003G036082E0AtanDown ^ 2) 5 1 = q11EdgeS003G036082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge8 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (-1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1150856277613328381481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH6)) = q11EdgeS003G036082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E0AtanDown ^ 2) 5 0 q11EdgeS003G036082E0AtanH6 q11EdgeS003G036082E0AtanH5 q11EdgeS003G036082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2473eb1424dede93 : q11EdgeS003G036082E0AtanH4 = N3.frac (13287826309262400966334607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanH4_exact : hsum (-q11EdgeS003G036082E0AtanDown ^ 2) 4 2 = q11EdgeS003G036082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge8 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (-1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E0AtanH4 = N3.frac (13287826309262400966334607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2473eb1424dede93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1150856277613328381481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1150856277613328381481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH5) = N3.frac (-1150856277613328381481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1150856277613328381481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287826309262400966334607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH5)) = N3.frac (13287826309262400966334607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287826309262400966334607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287826309262400966334607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH5)) = q11EdgeS003G036082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E0AtanDown ^ 2) 4 1 q11EdgeS003G036082E0AtanH5 q11EdgeS003G036082E0AtanH4 q11EdgeS003G036082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e53f7b3c2d2664cd : q11EdgeS003G036082E0AtanH3 = N3.frac (16064623938610270850377088354985422398752733807095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanH3_exact : hsum (-q11EdgeS003G036082E0AtanDown ^ 2) 3 3 = q11EdgeS003G036082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge8 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (-1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E0AtanH3 = N3.frac (16064623938610270850377088354985422398752733807095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e53f7b3c2d2664cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E0AtanH4 = N3.frac (13287826309262400966334607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2473eb1424dede93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1150856277613328381481 : Int) * (13287826309262400966334607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1699153147094464266206400699098688208932023663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH4) = N3.frac (-1699153147094464266206400699098688208932023663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1699153147094464266206400699098688208932023663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064623938610270850377088354985422398752733807095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH4)) = N3.frac (16064623938610270850377088354985422398752733807095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064623938610270850377088354985422398752733807095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064623938610270850377088354985422398752733807095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH4)) = q11EdgeS003G036082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E0AtanDown ^ 2) 3 2 q11EdgeS003G036082E0AtanH4 q11EdgeS003G036082E0AtanH3 q11EdgeS003G036082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8d056141385a993f : q11EdgeS003G036082E0AtanH2 = N3.frac (135954783621399358464592930732827608765064312446572752141841954461409684277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanH2_exact : hsum (-q11EdgeS003G036082E0AtanDown ^ 2) 2 4 = q11EdgeS003G036082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge8 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (-1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E0AtanH2 = N3.frac (135954783621399358464592930732827608765064312446572752141841954461409684277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d056141385a993f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E0AtanH3 = N3.frac (16064623938610270850377088354985422398752733807095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e53f7b3c2d2664cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1150856277613328381481 : Int) * (16064623938610270850377088354985422398752733807095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-18488073307246982664195364875423390730389522569981526704344607624407695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH3) = N3.frac (-18488073307246982664195364875423390730389522569981526704344607624407695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-18488073307246982664195364875423390730389522569981526704344607624407695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135954783621399358464592930732827608765064312446572752141841954461409684277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH3)) = N3.frac (135954783621399358464592930732827608765064312446572752141841954461409684277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135954783621399358464592930732827608765064312446572752141841954461409684277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135954783621399358464592930732827608765064312446572752141841954461409684277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH3)) = q11EdgeS003G036082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E0AtanDown ^ 2) 2 3 q11EdgeS003G036082E0AtanH3 q11EdgeS003G036082E0AtanH2 q11EdgeS003G036082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07951d0939807106 : q11EdgeS003G036082E0AtanH1 = N3.frac (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanH1_exact : hsum (-q11EdgeS003G036082E0AtanDown ^ 2) 1 5 = q11EdgeS003G036082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge8 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (-1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E0AtanH1 = N3.frac (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07951d0939807106
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E0AtanH2 = N3.frac (135954783621399358464592930732827608765064312446572752141841954461409684277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d056141385a993f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1150856277613328381481 : Int) * (135954783621399358464592930732827608765064312446572752141841954461409684277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-156464416202249170605862292987121382958053982806295862869334556990533191486691765460271623674237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH2) = N3.frac (-156464416202249170605862292987121382958053982806295862869334556990533191486691765460271623674237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-156464416202249170605862292987121382958053982806295862869334556990533191486691765460271623674237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH2)) = N3.frac (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH2)) = q11EdgeS003G036082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E0AtanDown ^ 2) 1 4 q11EdgeS003G036082E0AtanH2 q11EdgeS003G036082E0AtanH1 q11EdgeS003G036082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e73ffa8d241cbece : q11EdgeS003G036082E0AtanH0 = N3.frac (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanH0_exact : hsum (-q11EdgeS003G036082E0AtanDown ^ 2) 0 6 = q11EdgeS003G036082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge8 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (-1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082E0AtanH0 = N3.frac (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e73ffa8d241cbece
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082E0AtanH1 = N3.frac (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07951d0939807106
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1150856277613328381481 : Int) * (821885615580943634210265769996316199973167079158892428841003015340582994851086536462459588599559049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-315290740057141252460283937985123723987534463627203377463186618463424858850437334321659884807143533921979081317819190523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH1) = N3.frac (-315290740057141252460283937985123723987534463627203377463186618463424858850437334321659884807143533921979081317819190523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-315290740057141252460283937985123723987534463627203377463186618463424858850437334321659884807143533921979081317819190523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH1)) = N3.frac (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082E0AtanDown ^ 2)) * q11EdgeS003G036082E0AtanH1)) = q11EdgeS003G036082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082E0AtanDown ^ 2) 0 5 q11EdgeS003G036082E0AtanH1 q11EdgeS003G036082E0AtanH0 q11EdgeS003G036082E0AtanH1_exact hBridge33
theorem q11EdgeS003G036082E0AtanP0_exact : (q11EdgeS003G036082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eee60c210006d224 : q11EdgeS003G036082E0AtanP1 = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanP1_exact : (q11EdgeS003G036082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G036082E0AtanP1 = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eee60c210006d224
  have hBridge2 : q11EdgeS003G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge10 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1150856277613328381481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0AtanP0 * (q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1150856277613328381481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1150856277613328381481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E0AtanP0 * (q11EdgeS003G036082E0AtanDown ^ 2)) = q11EdgeS003G036082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0AtanDown ^ 2) 0 q11EdgeS003G036082E0AtanP0 q11EdgeS003G036082E0AtanP1 q11EdgeS003G036082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8acedf9d773371f : q11EdgeS003G036082E0AtanP2 = N3.frac (1324470171722006364755490516004103063753361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanP2_exact : (q11EdgeS003G036082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G036082E0AtanP2 = N3.frac (1324470171722006364755490516004103063753361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8acedf9d773371f
  have hBridge2 : q11EdgeS003G036082E0AtanP1 = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eee60c210006d224
  have hBridge3 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge10 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1150856277613328381481 : Int) * (1150856277613328381481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1324470171722006364755490516004103063753361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0AtanP1 * (q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (1324470171722006364755490516004103063753361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1324470171722006364755490516004103063753361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1324470171722006364755490516004103063753361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E0AtanP1 * (q11EdgeS003G036082E0AtanDown ^ 2)) = q11EdgeS003G036082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0AtanDown ^ 2) 1 q11EdgeS003G036082E0AtanP1 q11EdgeS003G036082E0AtanP2 q11EdgeS003G036082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f15ebac0c2497e5 : q11EdgeS003G036082E0AtanP3 = N3.frac (1524274811637874070654928128922756489164528746343959259103907641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanP3_exact : (q11EdgeS003G036082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G036082E0AtanP3 = N3.frac (1524274811637874070654928128922756489164528746343959259103907641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f15ebac0c2497e5
  have hBridge2 : q11EdgeS003G036082E0AtanP2 = N3.frac (1324470171722006364755490516004103063753361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8acedf9d773371f
  have hBridge3 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge10 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1324470171722006364755490516004103063753361 : Int) * (1150856277613328381481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1524274811637874070654928128922756489164528746343959259103907641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0AtanP2 * (q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (1524274811637874070654928128922756489164528746343959259103907641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1524274811637874070654928128922756489164528746343959259103907641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1524274811637874070654928128922756489164528746343959259103907641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E0AtanP2 * (q11EdgeS003G036082E0AtanDown ^ 2)) = q11EdgeS003G036082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0AtanDown ^ 2) 2 q11EdgeS003G036082E0AtanP2 q11EdgeS003G036082E0AtanP3 q11EdgeS003G036082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_91757d0b435eb4f0 : q11EdgeS003G036082E0AtanP4 = N3.frac (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanP4_exact : (q11EdgeS003G036082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G036082E0AtanP4 = N3.frac (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91757d0b435eb4f0
  have hBridge2 : q11EdgeS003G036082E0AtanP3 = N3.frac (1524274811637874070654928128922756489164528746343959259103907641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f15ebac0c2497e5
  have hBridge3 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge10 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1524274811637874070654928128922756489164528746343959259103907641 : Int) * (1150856277613328381481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0AtanP3 * (q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E0AtanP3 * (q11EdgeS003G036082E0AtanDown ^ 2)) = q11EdgeS003G036082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0AtanDown ^ 2) 3 q11EdgeS003G036082E0AtanP3 q11EdgeS003G036082E0AtanP4 q11EdgeS003G036082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7beb04a2fc9db2ef : q11EdgeS003G036082E0AtanP5 = N3.frac (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanP5_exact : (q11EdgeS003G036082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G036082E0AtanP5 = N3.frac (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7beb04a2fc9db2ef
  have hBridge2 : q11EdgeS003G036082E0AtanP4 = N3.frac (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91757d0b435eb4f0
  have hBridge3 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge10 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1754221235781321028302878984589103660666054335045256644283240032380716144857038796321 : Int) * (1150856277613328381481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0AtanP4 * (q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E0AtanP4 * (q11EdgeS003G036082E0AtanDown ^ 2)) = q11EdgeS003G036082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0AtanDown ^ 2) 4 q11EdgeS003G036082E0AtanP4 q11EdgeS003G036082E0AtanP5 q11EdgeS003G036082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e8212b65e886700 : q11EdgeS003G036082E0AtanP6 = N3.frac (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanP6_exact : (q11EdgeS003G036082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G036082E0AtanP6 = N3.frac (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9e8212b65e886700
  have hBridge2 : q11EdgeS003G036082E0AtanP5 = N3.frac (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7beb04a2fc9db2ef
  have hBridge3 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33924272691 : Int) * (-33924272691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1150856277613328381481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082E0AtanDown ^ 2) = (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanDown) := pow_two q11EdgeS003G036082E0AtanDown
  have hBridge10 : (q11EdgeS003G036082E0AtanDown ^ 2) = N3.frac (1150856277613328381481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2018856521521543976075820247326831573551850322334738035901033911687531389458655030699400903994983347331401 : Int) * (1150856277613328381481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082E0AtanP5 * (q11EdgeS003G036082E0AtanDown ^ 2)) = N3.frac (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082E0AtanP5 * (q11EdgeS003G036082E0AtanDown ^ 2)) = q11EdgeS003G036082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082E0AtanDown ^ 2) 5 q11EdgeS003G036082E0AtanP5 q11EdgeS003G036082E0AtanP6 q11EdgeS003G036082E0AtanP5_exact hBridge19
def q11EdgeS003G036082E0AtanSeries : QI := ⟨((-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731 : Rat) / (5005 * 2 ^ 520)), ((-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G036082E0AtanShifted : QI := ⟨((350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461 : Rat) / (477313995361328125 * 2 ^ 520)), ((350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082E0AtanPositive : QI := ⟨((2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082E0AtanValue : QI := ⟨((745832725715 : Rat) / 549755813888), ((186458181429 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_98f5f87c304e2db0 : q11EdgeS003G036082E0AtanSeries.lo = N3.frac (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5feeead61833b05 : q11EdgeS003G036082E0AtanSeries.hi = N3.frac (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanSeries_exact : atser q11EdgeS003G036082E0AtanRatio = q11EdgeS003G036082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082E0AtanRatio q11EdgeS003G036082E0AtanDown q11EdgeS003G036082E0AtanUp q11EdgeS003G036082E0AtanH0 q11EdgeS003G036082E0AtanP6 q11EdgeS003G036082E0AtanSeries
    q11EdgeS003G036082E0AtanDown_exact q11EdgeS003G036082E0AtanUp_exact q11EdgeS003G036082E0AtanH0_exact q11EdgeS003G036082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E0AtanDown = N3.frac (-33924272691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082E0AtanUp = N3.frac (-16962136345) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082E0AtanH0 = N3.frac (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e73ffa8d241cbece
  have hBridge7 : q11EdgeS003G036082E0AtanP6 = N3.frac (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9e8212b65e886700
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-33924272691 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33924272690 rfl
  have hBridge11 : q11EdgeS003G036082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-33924272691 : Int) * (993850912323402665765068597283174447892949195775623849062340665649685909617633422598091801128045921568900742128189965759237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-33715669363858244414410517236555271716443778893701408706233869400238401476368975770293307957719171251273787321068988076666308840096767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanH0) = N3.frac (-33715669363858244414410517236555271716443778893701408706233869400238401476368975770293307957719171251273787321068988076666308840096767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G036082E0AtanDown) = N3.frac (33924272691) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33924272691) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33924272691 : Int) * (2323413701393676478385565769878524804976388854253851328397689252716769162742832690563093185248082885670405443416392835858184881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (78820119980084727595784500615674429428826609308160707801535802303443689665387613700451595556799742298453010610988481223231866907337384771 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G036082E0AtanDown) * q11EdgeS003G036082E0AtanP6) = N3.frac (78820119980084727595784500615674429428826609308160707801535802303443689665387613700451595556799742298453010610988481223231866907337384771) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78820119980084727595784500615674429428826609308160707801535802303443689665387613700451595556799742298453010610988481223231866907337384771 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (78820119980084727595784500615674429428826609308160707801535802303443689665387613700451595556799742298453010610988481223231866907337384771 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G036082E0AtanDown) * q11EdgeS003G036082E0AtanP6) / (13 : Rat)) = N3.frac (78820119980084727595784500615674429428826609308160707801535802303443689665387613700451595556799742298453010610988481223231866907337384771) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-33715669363858244414410517236555271716443778893701408706233869400238401476368975770293307957719171251273787321068988076666308840096767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (78820119980084727595784500615674429428826609308160707801535802303443689665387613700451595556799742298453010610988481223231866907337384771 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanH0) - (((-q11EdgeS003G036082E0AtanDown) * q11EdgeS003G036082E0AtanP6) / (13 : Rat))) = N3.frac (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-33715669363858244414410517236555271716443778893701408706233869400238401476368975770293307957719171251273787321068988076666308840096767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (78820119980084727595784500615674429428826609308160707801535802303443689665387613700451595556799742298453010610988481223231866907337384771 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-529876661854256225106437014889823685333921651273808656451763922346483786730056537225072458460559489663104277881557171719218968229307633231100237046355329792061 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanH0) + (((-q11EdgeS003G036082E0AtanDown) * q11EdgeS003G036082E0AtanP6) / (13 : Rat))) = N3.frac (-529876661854256225106437014889823685333921651273808656451763922346483786730056537225072458460559489663104277881557171719218968229307633231100237046355329792061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16962136345 : Int) * 1099511627776 - (-33924272691 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G036082E0AtanUp - q11EdgeS003G036082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-529876661854256225106437014889823685333921651273808656451763922346483786730056537225072458460559489663104277881557171719218968229307633231100237046355329792061 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanH0) + (((-q11EdgeS003G036082E0AtanDown) * q11EdgeS003G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G036082E0AtanUp - q11EdgeS003G036082E0AtanDown)) = N3.frac (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G036082E0AtanSeries.lo = N3.frac (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f5f87c304e2db0
  have hBridge53 : q11EdgeS003G036082E0AtanSeries.hi = N3.frac (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5feeead61833b05
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanH0) - (((-q11EdgeS003G036082E0AtanDown) * q11EdgeS003G036082E0AtanP6) / (13 : Rat))) = q11EdgeS003G036082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G036082E0AtanDown * q11EdgeS003G036082E0AtanH0) + (((-q11EdgeS003G036082E0AtanDown) * q11EdgeS003G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G036082E0AtanUp - q11EdgeS003G036082E0AtanDown)) = q11EdgeS003G036082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_46d728f497a75875 : q11EdgeS003G036082E0AtanShifted.lo = N3.frac (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8401df21841d12d : q11EdgeS003G036082E0AtanShifted.hi = N3.frac (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanShifted_exact : atanS q11EdgeS003G036082E0AtanReduced = q11EdgeS003G036082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082E0AtanReduced q11EdgeS003G036082E0AtanRatio q11EdgeS003G036082E0AtanIndex q11EdgeS003G036082E0AtanSeries q11EdgeS003G036082E0AtanShifted
    q11EdgeS003G036082E0AtanIndex_exact q11EdgeS003G036082E0AtanRatio_exact q11EdgeS003G036082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082E0AtanSeries.lo = N3.frac (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f5f87c304e2db0
  have hBridge9 : q11EdgeS003G036082E0AtanSeries.hi = N3.frac (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5feeead61833b05
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-529876661854256225167128507274488925582675716747877967111960411513767531737239104998724099502907952212452006460292973289027786399768763772988774565005116065731 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082E0AtanSeries.lo) = N3.frac (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-529876661838631873612105473771758791198806853913536922747725741736433706147131551672279531531857357617271500565902237928956328081715916112825399178397347461181 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082E0AtanSeries.hi) = N3.frac (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082E0AtanShifted.lo = N3.frac (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46d728f497a75875
  have hBridge21 : q11EdgeS003G036082E0AtanShifted.hi = N3.frac (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8401df21841d12d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082E0AtanSeries.lo) = q11EdgeS003G036082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082E0AtanSeries.hi) = q11EdgeS003G036082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_df26448fa2e3b198 : q11EdgeS003G036082E0AtanPositive.lo = N3.frac (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d8b8f09a07f3bc9 : q11EdgeS003G036082E0AtanPositive.hi = N3.frac (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082E0AtanPositive_exact : atanP q11EdgeS003G036082E0AtanMagnitude = q11EdgeS003G036082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082E0AtanMagnitude q11EdgeS003G036082E0AtanReduced q11EdgeS003G036082E0AtanShifted q11EdgeS003G036082E0AtanPositive
    q11EdgeS003G036082E0AtanReduced_exact q11EdgeS003G036082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E0AtanMagnitude = N3.frac (187391164002014013649) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (187391164002014013649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146639467570764013648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082E0AtanShifted.lo = N3.frac (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46d728f497a75875
  have hBridge24 : q11EdgeS003G036082E0AtanShifted.hi = N3.frac (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8401df21841d12d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (350823406608863924635991635932395353331037966288654307340893908607966511880173375341486809923270921664663371646550007883788307926323360470400755780955093135087629305611861587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082E0AtanShifted.hi) = N3.frac (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (350823406607373870353862219867972380078993929773061406357401229636241899723865502288921405832012313501206081293165864492395330559249613850733781623951084803137257276155052461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082E0AtanShifted.lo) = N3.frac (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082E0AtanPositive.lo = N3.frac (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df26448fa2e3b198
  have hBridge46 : q11EdgeS003G036082E0AtanPositive.hi = N3.frac (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d8b8f09a07f3bc9
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082E0AtanShifted.hi) = q11EdgeS003G036082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082E0AtanShifted.lo) = q11EdgeS003G036082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082E0AtanValue_exact : atanI q11EdgeS003G036082E0AtanArgument = q11EdgeS003G036082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082E0AtanArgument q11EdgeS003G036082E0AtanMagnitude q11EdgeS003G036082E0AtanPositive q11EdgeS003G036082E0AtanValue
    q11EdgeS003G036082E0AtanMagnitude_exact q11EdgeS003G036082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E0AtanArgument = N3.frac (187391164002014013649) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (187391164002014013649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187391164002014013649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082E0AtanPositive.lo = N3.frac (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df26448fa2e3b198
  have hBridge10 : q11EdgeS003G036082E0AtanPositive.hi = N3.frac (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d8b8f09a07f3bc9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1491665451430 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 440531235292658986211261067504332530671295580057001069407995123054397225834227691056582711907360782348663664539149425561280319499919685890463821513654046230328577462766665728 rfl
  have hInt13 : (2222662479886746845361004878274871141883343457481559754646637461022324283029237919392802739821161006278300720130989224828459382680313539019277441105557678436410695109071028653 : Int) * 1099511627776 < ((1491665451430 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1197800763959360019730340375757880845013133763987552857728392206677717739266311923662493969301754248305355120866694389978832917401295953332727106544828641769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G036082E0AtanPositive.lo) = N3.frac (1491665451430) 1099511627776 := root129_rdn_cert (1491665451430 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1491665451432 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 440531254266178801431205785153464155867335683579607535091979082774341763333140377924787061452052401578296145645332886075857726260379325706375073851986504579257458715938258943 rfl
  have hInt17 : (2222662479888236899651325954335554210165095501213463722508552286714271664821227729094028718737922312515353393890418943373122453974416504716644981447067764964477021778820251219 : Int) * 1099511627776 ≤ (1491665451432 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1197800744985840204510395658108749219817093660464946392044408246957773201767399236794289619757062629075722639760510929464255510640836313516815854206496183420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G036082E0AtanPositive.hi) = N3.frac (1491665451432) 1099511627776 := root129_rup_cert (1491665451432 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082E0AtanValue.lo = N3.frac (745832725715) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G036082E0AtanValue.hi = N3.frac (186458181429) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1491665451430 : Int) * 549755813888 = (745832725715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082E0AtanPositive.lo) = q11EdgeS003G036082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1491665451432 : Int) * 137438953472 = (186458181429 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082E0AtanPositive.hi) = q11EdgeS003G036082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082E0 : EV := ⟨⟨((357127059377 : Rat) / 1099511627776), ((178563530783 : Rat) / 549755813888)⟩, ⟨((1863471351987 : Rat) / 2199023255552), ((1863471353905 : Rat) / 2199023255552)⟩, ⟨((745832725715 : Rat) / 549755813888), ((186458181429 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G036082E0AtU_exact : edge q11EdgeS003G036082E0U q11EdgeS003G036082Y = q11EdgeS003G036082E0 := by
  refine q11Edge082_exact q11EdgeS003G036082E0U q11EdgeS003G036082Y q11EdgeS003G036082E0LogArgument q11EdgeS003G036082E0AtanArgument q11EdgeS003G036082E0LogValue q11EdgeS003G036082E0AtanValue q11EdgeS003G036082E0
    q11EdgeS003G036082E0LogArgument_exact q11EdgeS003G036082E0AtanArgument_exact q11EdgeS003G036082E0LogValue_exact q11EdgeS003G036082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082E0U = N3.frac (187391164002014013649) (82178501983928005000) := rfl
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
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (187391164002014013649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187391164002014013649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082E0LogValue.lo = N3.frac (1863471351987) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082E0LogValue.hi = N3.frac (1863471353905) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1863471351987 : Int) * (2199023255552 : Int) = (1863471351987 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.lo) = N3.frac (1863471351987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1863471353905 : Int) * (2199023255552 : Int) = (1863471353905 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.hi) = N3.frac (1863471353905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082E0AtanValue.lo = N3.frac (745832725715) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G036082E0AtanValue.hi = N3.frac (186458181429) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1863471351987 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-335551903565 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.lo) - (1 : Rat)) = N3.frac (-335551903565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187391164002014013649 : Int) * (-335551903565 : Int) * (36142487393816770467176906752000 : Int) = (-12575892358427381154745568351737 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.lo) - (1 : Rat))) = N3.frac (-12575892358427381154745568351737) (36142487393816770467176906752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (745832725715 : Int) * (564726365528387038549639168 : Int) = (379924360335367820057421875 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.lo) = N3.frac (379924360335367820057421875) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (36142487393816770467176906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12575892358427381154745568351737 : Int) * 564726365528387038549639168 + (379924360335367820057421875 : Int) * 36142487393816770467176906752000) * (36142487393816770467176906752000 : Int) = (11739266703036159328929431648263 : Int) * 36142487393816770467176906752000 * 564726365528387038549639168 := rfl
  have hBridge57 : ((q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.lo)) = N3.frac (11739266703036159328929431648263) (36142487393816770467176906752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1863471353905 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-335551901647 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.hi) - (1 : Rat)) = N3.frac (-335551901647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187391164002014013649 : Int) * (-335551901647 : Int) * (180712436969083852335884533760000 : Int) = (-62879461432720653217864963579903 : Int) * 82178501983928005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.hi) - (1 : Rat))) = N3.frac (-62879461432720653217864963579903) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (141181591382096759637409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (186458181429 : Int) * (141181591382096759637409792 : Int) = (94981090083969304065703125 : Int) * 16435700396785601 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.hi) = N3.frac (94981090083969304065703125) (141181591382096759637409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141181591382096759637409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (180712436969083852335884533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-62879461432720653217864963579903 : Int) * 141181591382096759637409792 + (94981090083969304065703125 : Int) * 180712436969083852335884533760000) * (180712436969083852335884533760000 : Int) = (58696333874760055986235036420097 : Int) * 180712436969083852335884533760000 * 141181591382096759637409792 := rfl
  have hBridge77 : ((q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.hi)) = N3.frac (58696333874760055986235036420097) (180712436969083852335884533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (36142487393816770467176906752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (357127059377 : Int) * 36142487393816770467176906752000 ≤ (11739266703036159328929431648263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27808575848619991831485599449088 rfl
  have hInt80 : (11739266703036159328929431648263 : Int) * 1099511627776 < ((357127059377 : Int)+1) * 36142487393816770467176906752000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8333911545196778635691307302911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.lo))) = N3.frac (357127059377) 1099511627776 := root129_rdn_cert (357127059377 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (180712436969083852335884533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((357127061566 : Int)-1) * 180712436969083852335884533760000 < (58696333874760055986235036420097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101807544045372997144655295414271 rfl
  have hInt84 : (58696333874760055986235036420097 : Int) * 1099511627776 ≤ (357127061566 : Int) * 180712436969083852335884533760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78904892923710855191229238345728 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.hi))) = N3.frac (357127061566) 1099511627776 := root129_rup_cert (357127061566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082E0.g.lo = N3.frac (357127059377) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (357127059377 : Int) * 1099511627776 = (357127059377 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.lo))) = q11EdgeS003G036082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082E0.g.hi = N3.frac (178563530783) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (357127061566 : Int) * 549755813888 = (178563530783 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082E0AtanValue.hi))) = q11EdgeS003G036082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082E0.l.lo = N3.frac (1863471351987) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1863471351987 : Int) * 2199023255552 = (1863471351987 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.lo) = q11EdgeS003G036082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082E0.l.hi = N3.frac (1863471353905) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1863471353905 : Int) * 2199023255552 = (1863471353905 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082E0LogValue.hi) = q11EdgeS003G036082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082E0.a.lo = N3.frac (745832725715) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (745832725715 : Int) * 549755813888 = (745832725715 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G036082E0AtanValue.lo = q11EdgeS003G036082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082E0.a.hi = N3.frac (186458181429) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (186458181429 : Int) * 137438953472 = (186458181429 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G036082E0AtanValue.hi = q11EdgeS003G036082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082E0_exact : edge (q11EdgeS003G036082X) q11EdgeS003G036082Y = q11EdgeS003G036082E0 := by
  rw [q11EdgeS003G036082E0U_exact]
  exact q11EdgeS003G036082E0AtU_exact

end Li2Lean.P0.Q11Data
end
